{-# language BangPatterns #-}
{-# language DeriveFunctor #-}
{-# language ScopedTypeVariables #-}
{-# LANGUAGE GADTs #-}

-- for debugging
{-# language StandaloneDeriving #-}
{-# language FlexibleInstances #-}
{-# language FlexibleContexts #-}
{-# language UndecidableInstances #-}
{-# language TypeOperators #-}

{- OPTIONS_GHC -ddump-simpl #-}
module Simplified (incSort) where

import Data.Sequence.Internal
  ( Seq (..)
  , FingerTree (..)
  , Node (..)
  , Digit (..)
  , Elem (..)
  )
import qualified Data.Sequence as S
import System.Random
import Data.Sequence (index, splitAt)
import Prelude hiding (splitAt)
--import Debug.Trace
import Control.Exception (assert)
import Data.Foldable (foldr')
import qualified Data.List as L
import SeqInternals

-- A tree of chunks annotated by total length. Every element in a chunk is
-- less than or equal to every element in the following chunks.
type Parted a = FingerTree (Chunk a)

data Chunk a = ChunkSorted !(Seq a) | ChunkUnsorted !(Seq a)
  deriving (Show)

--data Sortedness = Unsorted | Sorted
--  deriving (Show)

instance Sized (Chunk a) where
  size (ChunkSorted s) = length s
  size (ChunkUnsorted s) = length s

-- Partition a sequence around a particular value, maintaining the ordering of
-- equal values.
partitionSeq :: Ord a => a -> Seq a -> StrictTriple (Seq a) (Seq a) (Seq a)
partitionSeq pivot input =
  case foldr' go (TripleS [] [] []) input of
    TripleS less same more -> TripleS (S.fromList less) (S.fromList same) (S.fromList more)
  where
    go a (TripleS less same more) = case compare a pivot of
      LT -> TripleS (a : less) same more
      EQ -> TripleS less (a : same) more
      GT -> TripleS less same (a : more)

-- TODO: I think we want to do something special with the Nodes whose children are
-- Elems so we don't end up allocating thunks to unpack singletons.
incSort :: Ord a => StdGen -> Seq a -> Seq a
incSort !_g (Seq EmptyT) = S.empty
incSort !_g s@(Seq (Single _)) = s
incSort g s = assert (valid res) res
  where
    res = Seq $ doSort Zero (length s) 1 g (Single (ChunkUnsorted s))

data Depth a b where
  Zero :: Depth a (Elem a)
  Succ :: !(Depth a b) -> Depth a (Node b)

doSort :: forall a b. Ord a => Depth a b -> Int -> Int -> StdGen -> Parted a -> FingerTree b
-- This is awful. It would be nicer to use some sort of appropriate functor, I imagine.
doSort !depth n !mSize = case n of
    0 -> emptyTree
    1 -> \g p -> Single (buildItem depth mSize g p)
    2 -> deepA 1 one emptyTree 1 one
    3 -> deepA 2 two emptyTree 1 one
    4 -> deepA 2 two emptyTree 2 two
    5 -> deepA 3 three emptyTree 2 two
    6 -> deepA 3 three emptyTree 3 three
    _ -> case n `quotRem` 3 of
           (q,0) -> deepA 3 three (doSort (Succ depth) (q - 2) mSize') 3 three
           (q,1) -> deepA 2 two (doSort (Succ depth) (q - 1) mSize') 2 two
           (q,_) -> deepA 3 three (doSort (Succ depth) (q - 1) mSize') 2 two
      where !mSize' = 3 * mSize
  where
    deepA :: Int -> (StdGen -> Parted a -> Digit b) -> (StdGen -> Parted a -> FingerTree (Node b)) -> Int -> (StdGen -> Parted a -> Digit b) -> StdGen -> Parted a -> FingerTree b
    deepA prl prg mg sfl sfg g p =
        Deep (n * mSize) (prg g1 left) (mg g2 mid) (sfg g3 right)
        where
          (left, mid, right) = deepSplitty prl sfl g''' p
          !(g1, g') = splitGen g
          !(g2, g'') = splitGen g'
          !(g3, g''') = splitGen g''

    -- If we inline this into deepA (which would be a much more natural way to
    -- write it), then deepA doesn't inline, which is mildly unfortunate.
    {-# NOINLINE deepSplitty #-}
    deepSplitty :: Int -> Int -> StdGen -> Parted a -> (Parted a, Parted a, Parted a)
    deepSplitty prl sfl g p =
      case divideParted g (prl * mSize) p of { TripleS left rest g' ->
      case divideParted g' (mSize * (n - prl - sfl)) rest of { TripleS mid right _g'' ->
        (left, mid, right)
      }}

    one :: StdGen -> Parted a -> Digit b
    one !g !p = One (buildItem depth mSize g p)

    -- Apply the child builders outside the lazy split binding. This lets lookup
    -- read a child's cached size without forcing its input partition.
    two :: StdGen -> Parted a -> Digit b
    two !g !p = Two (buildItem depth mSize g1 p1) (buildItem depth mSize g2 p2)
      where
        !(g1, g') = splitGen g
        !(g2, g'') = splitGen g'
        (p1, p2) =
          case divideParted g'' mSize p of
            (TripleS p1' p2' _) -> (p1', p2')

    three :: StdGen -> Parted a -> Digit b
    three !g !p =
      Three (buildItem depth mSize g1 p1) (buildItem depth mSize g2 p2) (buildItem depth mSize g3 p3)
      where
        !(g1, g') = splitGen g
        !(g2, g'') = splitGen g'
        !(g3, g''') = splitGen g''
        (p1, p2, p3) =
          case divideParted g''' mSize p of { TripleS p1' p' g'''' ->
          case divideParted g'''' mSize p' of { TripleS p2' p3' _ ->
            (p1', p2', p3') }}

    emptyTree _g _p = EmptyT

buildItem :: Ord a => Depth a b -> Int -> StdGen -> Parted a -> b
buildItem Zero !_ !_ (Single (ChunkSorted (Seq (Single x)))) = x
buildItem Zero !_ !_ (Single (ChunkUnsorted (Seq (Single x)))) = x
buildItem Zero !_ !_ !_ = error "Parted is not a singleton at the leaf"
buildItem (Succ depth) mSize g !p =
  case splitGen g of { (g1, g') ->
  case splitGen g' of { (g2, g'') ->
  case splitGen g'' of { (g3, g''') ->
    Node3 (3 * mSize) (buildItem depth mSize' g1 left) (buildItem depth mSize' g2 mid) (buildItem depth mSize' g3 right)
      where
        !mSize' = mSize `quot` 3
        (left, mid, right) =
          case divideParted g''' mSize' p of { TripleS left' rest g'''' ->
          case divideParted g'''' mSize' rest of { TripleS mid' right' _ ->
             (left', mid', right') }}}}}


choosePivot :: Ord a => StdGen -> Seq a -> StrictPair a StdGen
choosePivot g s
  | length s < 100
  = case uniformR (0, length s - 1) g
      of
        (i, g') -> (s `index` i) :*: g'
  | length s < 1000
  = case uniformListR 3 (0, length s - 1) g
      of
        (candindices, g') -> (L.sort (fmap (s `index`) candindices) !! 1) :*: g'
  | otherwise
  = case uniformListR 5 (0, length s - 1) g
      of
        (candindices, g') -> (L.sort (fmap (s `index`) candindices) !! 2) :*: g'

infixr 5 <<|
infixl 5 |>>
(<<|) :: Chunk a -> Parted a -> Parted a
ChunkUnsorted (Seq EmptyT) <<| p = p
s <<| p = s `consTree` p

(|>>) :: Parted a -> Chunk a -> Parted a
p |>> ChunkUnsorted (Seq EmptyT) = p
p |>> s = p `snocTree` s

divideParted :: Ord a => StdGen -> Int -> Parted a -> StrictTriple (Parted a) (Parted a) StdGen
divideParted g !_i EmptyT = TripleS EmptyT EmptyT g
divideParted g i p = assert (i >= 0) $
  case splitTreeN i p of
    Split before during after
      | i == size before
      -> assert (size before + size (during `consTree` after) == size p) $
         assert (size before == i) $
         TripleS before (during `consTree` after) g
      | let i' = i - size before
      ->
        let
          res = divideParted' g i' before during after
          good (TripleS l r _) = size l == i && i + size r == size p
        in assert (good res) res

divideParted' :: Ord a => StdGen -> Int -> Parted a -> Chunk a -> Parted a -> StrictTriple (Parted a) (Parted a) StdGen
divideParted' g 0 before during after = TripleS before (during <<| after) g
divideParted' g i before during after
  | i == size during = TripleS (before |>> during) after g
divideParted' g i before (ChunkSorted s) after
  = case splitAt i s of
      (left, right) -> TripleS (before |>> ChunkSorted left) (ChunkSorted right <<| after) g
divideParted' g i before (ChunkUnsorted s) after
  = case choosePivot g s of
      pivot :*: g' -> case partitionSeq pivot s of
        TripleS less same more
          | i < length less
          -> divideParted' g' i before (ChunkUnsorted less) (ChunkSorted same <<| ChunkUnsorted more <<| after)
          | let i' = i - length less
          , i' < length same
          -> divideParted' g' i' (before |>> ChunkUnsorted less) (ChunkSorted same) (ChunkUnsorted more <<| after)
          | let i' = i - length less - length same
          -> divideParted' g' i' (before |>> ChunkUnsorted less |>> ChunkSorted same) (ChunkUnsorted more) after

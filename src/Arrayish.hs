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
{-# OPTIONS_GHC -Wno-orphans #-}


{- OPTIONS_GHC -ddump-simpl #-}
module Arrayish {- (incSort) -} where

import Data.Sequence.Internal
  ( Seq (..)
  , FingerTree (..)
  , Node (..)
  , Digit (..)
  , Sized (..)
  , Elem (..)
  )
import qualified Data.Sequence as S
import System.Random
import Data.Sequence (index)
import Prelude hiding (splitAt)
--import Debug.Trace
import Control.Exception (assert)
import qualified Data.List as L
import ArrayLists (Chunk (..), newArrayLists)
import qualified ArrayLists as AL
import Data.Primitive.SmallArray
import SeqInternals
import Control.Monad.ST (runST)
import qualified Data.Foldable as F
import MergeSort (sortSplitArray)

deriving instance Show a => Show (FingerTree a)
deriving instance Show a => Show (Node a)
deriving instance Show a => Show (Elem a)
deriving instance Show a => Show (Digit a)

-- A tree of chunks annotated by total length. Every element in a chunk is
-- less than or equal to every element in the following chunks.
type Parted a = FingerTree (Chunk a)

--data Sortedness = Unsorted | Sorted
--  deriving (Show)

-- TODO: I think we want to do something special with the Nodes whose children are
-- Elems so we don't end up allocating thunks to unpack singletons.
incSort :: Ord a => StdGen -> Seq a -> Seq a
incSort !_g (Seq EmptyT) = S.empty
incSort !_g s@(Seq (Single _)) = s
incSort g s = assert (valid res) res
  where
    !(init_parted :*: g') = partitionSequence g s
    res = Seq $ doSort Zero (length s) 1 g' init_parted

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
-- Note: we want to avoid messing with tiny finger trees of tiny arrays, but in
-- might be tricky to prevent them altogether, particularly up at the top where
-- the 2-3 trees themselves are very small. One option might be to add some
-- more constructors for (sorted) chunks of just a few elements (e.g., 1 to 4).
buildItem Zero !_ !_ (Single (ChunkSorted ar)) = Elem $ indexSmallArray ar 0
buildItem Zero !_ !_ (Single (ChunkUnsorted (Single ar))) = Elem $ indexSmallArray ar 0
-- I thought we should probably sort in this situation too, but for some reason that
-- actually slows things down (at least for now). Interesting.
-- buildItem depth mSize !_ (Single (ChunkUnsorted (Single ar))) = buildSmallItem depth mSize 0 (sortArray compare ar)
buildItem depth mSize !_ (Single (ChunkSorted ar)) = buildSmallItem depth mSize 0 ar
buildItem Zero !_ !_ !_ = error "Parted is not a singleton at the leaf"
buildItem (Succ depth) mSize g !p =
  case splitGen g of { (g1, g') ->
  case splitGen g' of { (g2, g'') ->
  case splitGen g'' of { (g3, g''') ->
    Node3 mSize (buildItem depth mSize' g1 left) (buildItem depth mSize' g2 mid) (buildItem depth mSize' g3 right)
      where
        !mSize' = mSize `quot` 3
        (left, mid, right) =
          case divideParted g''' mSize' p of { TripleS left' rest g'''' ->
          case divideParted g'''' mSize' rest of { TripleS mid' right' _ ->
             (left', mid', right') }}}}}

-- Build a wee thing from a sorted chunk
buildSmallItem :: Depth a b -> Int -> Int -> SmallArray a -> b
buildSmallItem Zero !_ i sa = Elem $ indexSmallArray sa i
buildSmallItem (Succ depth) mSize i sa = Node3 mSize l m r
  where
    !l = buildSmallItem depth mSize' i sa
    !m = buildSmallItem depth mSize' (i + mSize') sa
    !r = buildSmallItem depth mSize' (i + 2*mSize') sa
    mSize' = mSize `quot` 3


{-
-- TODO: choose sample size cutoffs much more carefully. I suspect we'll want
-- to go up to 7-element samples at some size, and *possibly* even larger ones.
-- My intuition: the larger the sequence, the more expensive it is to choose a
-- "bad" pivot.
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
        -}

-- Select pivots from an unordered chunk
choosePivots :: Ord a => StdGen -> FingerTree (SmallArray a) -> StrictPair [a] StdGen
choosePivots g s =
  case uniformListR (target_pivots + over_sample * (target_pivots + 1)) (0, size_s - 1) g of
    (indices, g') ->
      let sample = L.sort (fmap (s `indexUnsorted`) indices)
      in mergeEquals (skipping over_sample sample) :*: g'
  where
    size_s = size s

    -- TODO: Lots of tuning.
    --
    -- target_pivots: The number of pivots we would like to select.
    --
    -- over_sample The number of unused sample elements skipped from each
    -- chosen pivot to the next.
    --
    -- There is no guarantee that we will actually get that many; if there are
    -- many repeated values in the chunk, we will likely come up short.
    -- Question: if we don't get what we're looking for, should we take what we
    -- can get or should we fall back to a power of two minus one?  An
    -- imbalanced search tree will obviously perform extra work, but is that
    -- worth worrying about?

    (target_pivots, over_sample)
      -- TODO: Try even larger targets and over-samples for really big chunks?
      -- Note: if we decide to grow them indefinitely, then we have to be very
      -- careful about the rate lest we lose the desired big-O performance.
      | size_s < 1000 = (1, 1)
      | size_s < 5000 = (3,3)
      | otherwise = (7, 3)

indexUnsorted :: FingerTree (SmallArray a) -> Int -> a
indexUnsorted ft i =
  case lookupTree i ft of
    Place i' sa -> indexSmallArray sa i'


-- Choose pivots from the initial sequence. This should probably be merged with
-- choosePivots, but I'm trying to avoid language extensions that containers
-- eschews.
choosePivotsSeq :: Ord a => StdGen -> Seq a -> StrictPair [a] StdGen
choosePivotsSeq g s =
  case uniformListR (target_pivots + over_sample * (target_pivots + 1)) (0, size_s - 1) g of
    (indices, g') ->
      let sample = L.sort (fmap (s `index`) indices)
      in mergeEquals (skipping over_sample sample) :*: g'
  where
    size_s = length s

    -- TODO: Lots of tuning.
    --
    -- target_pivots: The number of pivots we would like to select.
    --
    -- over_sample The number of unused sample elements skipped from each
    -- chosen pivot to the next.
    --
    -- There is no guarantee that we will actually get that many; if there are
    -- many repeated values in the chunk, we will likely come up short.
    -- Question: if we don't get what we're looking for, should we take what we
    -- can get or should we fall back to a power of two minus one?  An
    -- imbalanced search tree will obviously perform extra work, but is that
    -- worth worrying about?

    (target_pivots, over_sample)
      -- TODO: Try even larger targets and over-samples for really big chunks?
      -- Note: if we decide to grow them indefinitely, then we have to be very
      -- careful about the rate lest we lose the desired big-O performance.
      | size_s < 1000 = (1, 1)
      | otherwise = (3, 3)

-- | Given an ascending list, produce a *strictly* ascending one by dropping
-- all but one element of each run of duplicates.
mergeEquals :: Eq a => [a] -> [a]
mergeEquals [] = []
mergeEquals (a : as) = a : go a as
  where
    go !_x [] = []
    go x (y : zs)
      | x == y = go x zs
      | otherwise = y : go y zs

-- | Given a sorted sample, produce estimated quantiles by dropping @n@ elements,
-- taking one, dropping @n@, taking one, etc.
skipping :: Int -> [a] -> [a]
skipping n xs =
  case L.drop n xs of
    [] -> []
    a : as -> a : skipping n as


{-
infixr 5 <<|
infixl 5 |>>
(<<|) :: Chunk a -> Parted a -> Parted a
ChunkUnsorted (Seq EmptyT) <<| p = p
s <<| p = s `consTree` p

(|>>) :: Parted a -> Chunk a -> Parted a
p |>> ChunkUnsorted (Seq EmptyT) = p
p |>> s = p `snocTree` s
-}

divideParted :: Ord a => StdGen -> Int -> Parted a -> StrictTriple (Parted a) (Parted a) StdGen
divideParted g !_i EmptyT = TripleS EmptyT EmptyT g
divideParted g i p = assert (i >= 0) $
  case splitTreeN i p of
    Split before during after -> divideParted' g (i - size before) before during after

-- The chunk must be nonempty
divideParted' :: Ord a => StdGen -> Int -> Parted a -> Chunk a -> Parted a -> StrictTriple (Parted a) (Parted a) StdGen
divideParted' _ i _ _ _ | i < 0 = error "negative argument"
divideParted' _ i _ during _ | i > size during = error $ "index = " ++ show i ++ " size during = " ++ show (size during)
divideParted' g 0 before during after = TripleS before (during `consTree` after) g
divideParted' g i before during after
  | i == size during = TripleS (before `snocTree` during) after g
divideParted' g i before (ChunkSorted s) after
  = case splitSmallArrayAt i s of
      left :*: right -> TripleS (before `snocTree` ChunkSorted left) (ChunkSorted right `consTree` after) g
divideParted' g i before (ChunkUnsorted (Single ar)) after
  | length ar <= 256 -- 128
  , l :*: r <- sortSplitArray compare i ar
  = TripleS (before `snocTree` ChunkSorted l) (ChunkSorted r `consTree` after) g
divideParted' g i before (ChunkUnsorted s) after
  = case splitTreeN i broken of
      Split l m r -> divideParted' g' (i - size l) (before `appendTree0` l) m (r `appendTree0` after)
  where
    pivots :*: g' = choosePivots g s
    broken = runST $ do
      -- TODO: tune array sizes. It doesn't seem at all trivial to decide what
      -- these should look like, because we don't know how many repeated
      -- elements there are likely to be.  Perhaps we should ~double the size
      -- of each new array for an equal bucket instead of just chaining a new
      -- one of the same size? I'll probably leave those experiments for much
      -- later.
      let (szb, sze)
           | size s < 1000 = (max 2 (size s `quot` 2), max 2 (size s `quot` 4))
           | otherwise = (max 2 (min (size s `quot` 5) 2048), max 2 (min (size s `quot` 8) 2048))
      al <- newArrayLists szb sze pivots
      mapM_ (mapM_ (`AL.insert` al)) s
      AL.unsafeToChunks al

partitionSequence :: Ord a => StdGen -> Seq a -> StrictPair (Parted a) StdGen
partitionSequence g s =  broken :*: g'
  where
    pivots :*: g' = choosePivotsSeq g s
    broken = runST $ do
      al <- newArrayLists (max 2 (min 1024 (length s `quot` 5))) (max 2 (min 1024 (length s `quot` 8))) pivots
      mapM_ (`AL.insert` al) s
      AL.unsafeToChunks al

{-
-- | Sort an array and split it at the given point. These two operations are
-- combined because we may be able to save some copying and/or allocation that way.
-- TODO: Use an actual array sort here! I suspect a merge sort will be a reasonable
-- choice.
sortSplitArray :: Comparison a -> Int -> SmallArray a -> StrictPair (SmallArray a) (SmallArray a)
sortSplitArray cmp i sa = smallArrayFromListN i left_list :*: smallArrayFromListN (sizeofSmallArray sa - i) right_list
  where
    sorted_list = L.sortBy cmp (F.toList sa)
    (left_list, right_list) = L.splitAt i sorted_list
    -}

{-
sortArray :: Comparison a -> SmallArray a -> SmallArray a
sortArray cmp sa = smallArrayFromListN (sizeofSmallArray sa) (L.sortBy cmp (F.toList sa))
-}

type Comparison a = a -> a -> Ordering


-- | Split a small array in two. The split point should be in the *interior* of
-- the array, because we don't want empty chunks. This is checked by assertion
-- when compiled without optimization, but otherwise isn't.
splitSmallArrayAt :: Int -> SmallArray a -> StrictPair (SmallArray a) (SmallArray a)
splitSmallArrayAt i ar = assert (i > 0 && i < sizeofSmallArray ar) $
  cloneSmallArray ar 0 i :*: cloneSmallArray ar i (sizeofSmallArray ar - i)

{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE ViewPatterns #-}
{-# OPTIONS_GHC -fno-warn-orphans #-} -- TODO: Use our own Sized class instead?

{- OPTIONS_GHC -ddump-simpl #-}

module ArrayLists (Chunk (..), ArrayLists, newArrayLists, insert, unsafeToChunks) where

import Data.Primitive.SmallArray
import Data.Primitive.PrimArray
import Data.Primitive.Unlifted.SmallArray
--import Data.Primitive.Unlifted.Class
import Control.Monad.ST (ST) -- , runST, stToIO)
import Data.Foldable (for_)
-- import Data.Traversable (for)
import Data.Word (Word16)
--import Data.Sequence (Seq, (<|))
--import Debug.Trace
import SeqInternals
import Data.Sequence.Internal (FingerTree (..), Sized (..))
import Control.Monad (when)

data Chunk a
  = ChunkSorted !(SmallArray a)
  | ChunkUnsorted !(FingerTree (SmallArray a))  -- This list represents a *single* bucket
--  deriving Show
instance Sized (Chunk a) where
  size (ChunkSorted ar) = sizeofSmallArray ar
  size (ChunkUnsorted ars) = size ars

instance Sized (SmallArray a) where
  size = sizeofSmallArray

-- A binary search tree with static keys representing the pivots.
data ArrayLists s a = ArrayLists {
    _between_size :: !Int  -- The size of each array of elements not equal to pivots
  , _equal_size   :: !Int  -- The size of each array of elements equal to a pivot
     -- TODO Check whether we'd be better of using Word32 here
  , _cursors :: !(MutablePrimArray s Word16) -- The position within each array we're currently constructing
  , _in_progress :: !(SmallMutableUnliftedArray s (SmallMutableArray s a)) -- The arrays we're currently writing to
  , _complete :: !(SmallMutableArray s (FingerTree (SmallArray a))) -- The finished arrays
  , _pivots :: !(SmallArray a)
  }

{-
data ArrayListsFroz a = ArrayListsFroz {
    _between_size_froz :: !Int  -- The size of each array of elements not equal to pivots
  , _equal_size_froz   :: !Int  -- The size of each array of elements equal to a pivot
  , _cursors_froz :: !(PrimArray Word16) -- The position within each array we're currently constructing
  , _in_progress_froz :: !(SmallUnliftedArray (SmallArray a)) -- The arrays we're currently writing to
  , _complete_froz :: !(SmallArray [SmallArray a]) -- The finished arrays
  , _pivots_froz :: !(SmallArray a)
  }
  deriving Show

traverseUnlifted :: (Applicative f, PrimUnlifted a, PrimUnlifted b) => (a -> f b) -> SmallUnliftedArray a -> f (SmallUnliftedArray b)
traverseUnlifted f t = smallUnliftedArrayFromList <$> traverse f (smallUnliftedArrayToList t)

traverseUnliftedWithIndex :: (Applicative f, PrimUnlifted a, PrimUnlifted b) => (Int -> a -> f b) -> SmallUnliftedArray a -> f (SmallUnliftedArray b)
traverseUnliftedWithIndex f t = smallUnliftedArrayFromList <$> traverse (uncurry f) (zip [0 .. ] $ smallUnliftedArrayToList t)
-}

newArrayLists :: Int -> Int -> [a] -> ST s (ArrayLists s a)
newArrayLists !szb !sze !_pivots_list
  | szb > fromIntegral (maxBound :: Word16) ||
      sze > fromIntegral (maxBound :: Word16)
  = error "Chunk sizes must fit in Word16"
newArrayLists !szb !sze pivots_list = do
  let
    num_pivots = length pivots_list
    num_nodes = num_pivots * 2 + 1
  cursors <- newPrimArray num_nodes
  setPrimArray cursors 0 num_nodes 0
  in_progress <- unsafeNewSmallUnliftedArray num_nodes
  complete <- newSmallArray num_nodes EmptyT
  for_ [0..num_nodes - 1] (\i -> do
    writePrimArray cursors i 0
    sa <- newSmallArray (if i < num_pivots then sze else szb) (error "uninitialized array element")
    writeSmallUnliftedArray in_progress i sa)
  pivots_array <- fillPivotArray num_pivots pivots_list
  pure (ArrayLists szb sze cursors in_progress complete pivots_array)
-- I can't imagine why we'd ever want to inline this.
{-# NOINLINE newArrayLists #-}

fillPivotArray :: forall s a. Int -> [a] -> ST s (SmallArray a)
fillPivotArray num_pivots inorder = do
  ma0 <- newSmallArray num_pivots (error "oopsy")
  _ <- go 0 ma0 inorder -- There won't be any remains, so discard the empty list
  unsafeFreezeSmallArray ma0
  where
    go :: Int -> SmallMutableArray s a -> [a] -> ST s [a]
    go !i !_ma !as | i >= num_pivots = pure as
    go !i !ma as = do
      as' <- go (2 * i + 1) ma as
      as'' <- case as' of
        [] -> error "ayay"
        x : xs -> xs <$ writeSmallArray ma i x
      go (2 * i + 2) ma as''

insert :: forall s a. Ord a => a -> ArrayLists s a -> ST s ()
insert !item0 !al0 = go 0 item0 al0
  where
    go :: Int -> a -> ArrayLists s a -> ST s ()
    go ix !item al@(ArrayLists szb sze cursors in_progress complete pivots) =
      if ix >= sizeofSmallArray pivots
        then
          here
        else
          case compare item (indexSmallArray pivots ix) of
            EQ -> here
            LT -> go (ix * 2 + 1) item al
            GT -> go (ix * 2 + 2) item al
      where
        here = do
              cursor <- fromIntegral <$> readPrimArray cursors ix
              sma <- readSmallUnliftedArray in_progress ix
              let sz | ix < length pivots = sze
                     | otherwise = szb
              if cursor == sz
                then do
                  complete_list <- readSmallArray complete ix
                  sa <- unsafeFreezeSmallArray sma
                  writeSmallArray complete ix $! (complete_list `snocTree` sa)

                  new_sma <- newSmallArray sz item
                  writeSmallUnliftedArray in_progress ix new_sma
                  writePrimArray cursors ix 1
                else do
                  writeSmallArray sma cursor item
                  writePrimArray cursors ix (fromIntegral (cursor + 1))

{-
freezeArrayLists :: ArrayLists s a -> ST s (ArrayListsFroz a)
freezeArrayLists (ArrayLists szb sze cursors in_progress complete pivots) = do
  cursors_froz <- freezePrimArray cursors 0 =<< getSizeofMutablePrimArray cursors
  in_progress_things <- freezeSmallUnliftedArray in_progress 0 =<< getSizeofSmallMutableUnliftedArray in_progress
  in_progress_froz <- traverseUnliftedWithIndex (\i ma -> freezeSmallArray ma 0 (fromIntegral $ indexPrimArray cursors_froz i)) in_progress_things
  complete_froz <- freezeSmallArray complete 0 =<< getSizeofSmallMutableArray complete
  pure (ArrayListsFroz szb sze cursors_froz in_progress_froz complete_froz pivots)
  -}

unsafeToChunks :: ArrayLists s a -> ST s (FingerTree (Chunk a))
unsafeToChunks (ArrayLists _ _ cursors in_progress complete (length -> num_pivots)) = do
  num_nodes <- getSizeofSmallMutableArray complete
  for_ [0 .. num_nodes - 1] $ \i -> do
    cursor <- fromIntegral <$> readPrimArray cursors i
    mar <- readSmallUnliftedArray in_progress i
    shrinkSmallMutableArray mar cursor
    ar <- unsafeFreezeSmallArray mar
    when (not (null ar)) $ do
      complete_list <- readSmallArray complete i
      writeSmallArray complete i (complete_list `snocTree` ar)
  frozen_complete <- unsafeFreezeSmallArray complete
  pure (dfs num_pivots frozen_complete)

dfs :: Int -> SmallArray (FingerTree (SmallArray a)) -> FingerTree (Chunk a)
dfs num_pivots lists = go 0
  where
    go i
      | i < num_pivots
      = go (i * 2 + 1) `appendTree0` fmap ChunkSorted al `appendTree0` go (i * 2 + 2)
      | null al
      = EmptyT
      | otherwise
      = Single . ChunkUnsorted $ al
      where al = indexSmallArray lists i

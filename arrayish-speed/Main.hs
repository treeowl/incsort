{-# LANGUAGE TypeApplications #-}
module Main where
import System.Random
import Data.Sequence (fromList)
import Arrayish (incSort)
import Data.Sequence.Internal
  ( Sized (..), Seq (..), FingerTree (..)
  , Digit (..), Node (..), Elem (..))

main :: IO ()
main = do
  input <- newStdGen >>= \gen -> pure $ fromList $ fst $ uniformList @Int (10 ^ (6 :: Int)) gen
  sorted <- newStdGen >>= \g -> pure $ incSort g input
  print $ sum sorted
  print $ product sorted
  --print $ sorted `index` (5 * 10 ^ (5 :: Int))

class Valid a where
    valid :: a -> Bool

instance Valid (Elem a) where
    valid _ = True

instance Valid (Seq a) where
    valid (Seq xs) = valid xs

instance (Sized a, Valid a) => Valid (FingerTree a) where
    valid EmptyT = True
    valid (Single x) = valid x
    valid (Deep s pr m sf) =
        s == size pr + size m + size sf && valid pr && valid m && valid sf

instance (Sized a, Valid a) => Valid (Node a) where
    valid node = size node == sum (fmap size node) && all valid node

instance Valid a => Valid (Digit a) where
    valid = all valid


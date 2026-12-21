{-# LANGUAGE TypeApplications #-}
module Main where
import System.Random
import Data.Sequence (index, fromList)
import qualified Data.Sequence as S
import Arrayish (incSort)
import SeqInternals (valid)

main :: IO ()
main = do
  input <- newStdGen >>= \gen -> pure $ fromList $ fst $ uniformList @Int (10 ^ (6 :: Int)) gen
  sorted <- newStdGen >>= \g -> pure $ incSort g input
  print $ sum sorted
  print $ product sorted
  --print $ sorted `index` (5 * 10 ^ (5 :: Int))

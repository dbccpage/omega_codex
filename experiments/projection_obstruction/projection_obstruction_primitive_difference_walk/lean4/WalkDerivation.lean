-- Records order only. No claim in the paper is checked by this file.
inductive WalkStage where
  | ana000
  | ana001
  | walk
  | a000
  | b001
  | b002
  | d014
  | e003
  | e008
  | e017
  | e018
  | e020
  | e021
  | po010
  deriving DecidableEq, Repr

def intendedOrder : List WalkStage :=
  [ WalkStage.ana000
  , WalkStage.ana001
  , WalkStage.walk
  , WalkStage.a000
  , WalkStage.b001
  , WalkStage.b002
  , WalkStage.d014
  , WalkStage.e003
  , WalkStage.e008
  , WalkStage.e017
  , WalkStage.e018
  , WalkStage.e020
  , WalkStage.e021
  , WalkStage.po010
  ]

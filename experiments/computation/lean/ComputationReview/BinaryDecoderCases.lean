import Computation.BinaryCoding

namespace ComputationReview.BinaryDecoderCases
open OmegaCodex.Computation.BinaryCoding

private def indexBit (b : Bool) : Nat := if b then 1 else 0
private def lookupBit : Nat → Option Bool
  | 0 => some false
  | 1 => some true
  | _ => none

#guard encWord 2 indexBit [false] == [false, false]
#guard decWord 2 lookupBit [false, false] == some [false]
#guard decWord 2 lookupBit [false] == some [false]
#guard decWord 2 lookupBit [false, true] == none
end ComputationReview.BinaryDecoderCases

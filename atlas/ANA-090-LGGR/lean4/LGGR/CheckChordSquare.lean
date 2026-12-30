import LGGR.ChordSquare

/-! Executable face-parity census for comparison with the Rust vertex-label search.
Bits 0 through 4 denote 01, 13, 02, 23, 03 respectively. -/

open LGGR.ChordSquare

private def parityPair (labels : Nat) : Faces :=
  faces (xor (labels.testBit 0) (labels.testBit 1),
         xor (labels.testBit 2) (labels.testBit 3)) (labels.testBit 4)

private def minFlips (labels mask : Nat) : Option Nat :=
  let candidates := (List.range 32).filter fun edit =>
    (edit &&& mask) == edit && applyEdit (parityPair labels) (parityPair edit) == (false, false)
  (candidates.map fun e => ((List.range 5).filter e.testBit).length).min?

def main : IO Unit := do
  for labels in [:32] do
    for mask in [:32] do
      let cost := ((minFlips labels mask).map toString).getD "-"
      IO.println s!"{labels} {mask} {cost}"

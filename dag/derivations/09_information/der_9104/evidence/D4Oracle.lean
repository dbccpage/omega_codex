import Init.Data.Rat
import WitnessedDifference.LggrICancellation
open WitnessedDifference.EvaluatorGluingDefect

def bitAt (n bit : Nat) : Bool := (n / 2^bit) % 2 == 1
def triple (n : Nat) : EvalTriple := ⟨bitAt n 2, bitAt n 1, bitAt n 0⟩
def weights : List Rat := [0,1/3,1,5/2,7]
def main : IO Unit := do
  for i in List.range 8 do
    for j in List.range 8 do
      for wi in List.range 5 do
        for wj in List.range 5 do
          let ts := [triple i,triple j]
          let a := delta (triple i)
          let b := delta (triple j)
          let r : Rat := (a:Rat)*weights[wi]! + (b:Rat)*weights[wj]!
          let zw : Nat := (if a != 0 && weights[wi]! == 0 then 1 else 0) + (if b != 0 && weights[wj]! == 0 then 1 else 0)
          IO.println s!"{i} {j} {wi} {wj} {r.num}/{r.den} {sumDelta ts} {egd ts} {cnt ngd ts} {cnt pgd ts} {zw} {a} {b}"

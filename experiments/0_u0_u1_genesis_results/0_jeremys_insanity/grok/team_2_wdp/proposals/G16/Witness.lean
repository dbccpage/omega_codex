/-!
G16. Class count at horizon two: `1 + 15 + 495 + 4 * C(22, 4) = 29771`.

Init at leanprover/lean4 v4.33.0 has no `Nat.choose` and no `Nat.factorial`.
`factorial` and `choose` below are that ratio. The equality is `decide`.
This is not a minimum number of fields: the record has no field count.
-/

set_option autoImplicit false

namespace GrokCosmos

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => factorial n * (n + 1)

def choose (n k : Nat) : Nat :=
  if k ≤ n then factorial n / (factorial k * factorial (n - k)) else 0

structure HorizonTwoClassCount where
  maxTerms : Nat
  maxCount : Nat
  horizon : Nat
  classes : Nat
  deriving DecidableEq, Repr

def horizonTwoClassCount : HorizonTwoClassCount where
  maxTerms := 3
  maxCount := 4
  horizon := 2
  classes := 1 + 15 + 495 + 4 * choose 22 4

theorem g16_class_count : 1 + 15 + 495 + 4 * choose 22 4 = 29771 := by
  decide

theorem g16_horizon_two :
    horizonTwoClassCount.maxTerms = 3 ∧
    horizonTwoClassCount.maxCount = 4 ∧
    horizonTwoClassCount.horizon = 2 ∧
    horizonTwoClassCount.classes = 29771 := by
  decide

end GrokCosmos

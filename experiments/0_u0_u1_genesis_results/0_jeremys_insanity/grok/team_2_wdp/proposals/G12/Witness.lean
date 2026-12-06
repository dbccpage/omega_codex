/-!
G12. If `c0 + 2 * eps < c1` and `-eps ≤ e ≤ eps`, then `c0 + e` is
`DECIDE_0` and `c1 + e` is `DECIDE_1`.

Recomputed from `fm/lean/WitnessedDifference/WdpBatch6.lean` lines 64–81.
That module is not imported.
-/

set_option autoImplicit false

namespace GrokCosmos

inductive ThickenedVerdict where
  | DECIDE_0
  | DECIDE_1
  | ABSTAIN_NO_RULE
  deriving DecidableEq

def classify (c0 c1 eps y : Int) : ThickenedVerdict :=
  if y ≤ c0 + eps ∧ y < c1 - eps then
    .DECIDE_0
  else if c1 - eps ≤ y ∧ c0 + eps < y then
    .DECIDE_1
  else
    .ABSTAIN_NO_RULE

theorem separated_cell_soundness (c0 c1 eps e : Int)
    (hsep : c0 + 2 * eps < c1)
    (he_low : -eps ≤ e) (he_high : e ≤ eps) :
    classify c0 c1 eps (c0 + e) = .DECIDE_0 ∧
    classify c0 c1 eps (c1 + e) = .DECIDE_1 := by
  constructor
  · unfold classify
    have h1 : c0 + e ≤ c0 + eps ∧ c0 + e < c1 - eps := by
      constructor <;> omega
    simp [h1]
  · unfold classify
    have hnot0 : ¬ (c1 + e ≤ c0 + eps ∧ c1 + e < c1 - eps) := by omega
    have h1 : c1 - eps ≤ c1 + e ∧ c0 + eps < c1 + e := by
      constructor <;> omega
    simp [hnot0, h1]

theorem separated_cell_example :
    let c0 : Int := 0
    let eps : Int := 2
    let c1 : Int := 10
    c0 + 2 * eps < c1 ∧
    classify c0 c1 eps (c0 + (-2)) = .DECIDE_0 ∧
    classify c0 c1 eps (c0 + 0) = .DECIDE_0 ∧
    classify c0 c1 eps (c0 + 2) = .DECIDE_0 ∧
    classify c0 c1 eps (c1 + (-2)) = .DECIDE_1 ∧
    classify c0 c1 eps (c1 + 0) = .DECIDE_1 ∧
    classify c0 c1 eps (c1 + 2) = .DECIDE_1 := by
  decide

theorem far_left_under_separation :
    ((0 : Int) + 2 * 1 < 5) ∧ classify 0 5 1 (-100) = .DECIDE_0 := by
  decide

end GrokCosmos

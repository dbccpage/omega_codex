/-!
G11. On `Int`, `DECIDE_0` is `y ≤ c0 + eps` and `y < c1 - eps`.
`DECIDE_1` is the dual band. Every other reading abstains.

Recomputed from `fm/lean/WitnessedDifference/WdpBatch6.lean` lines 45–62.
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

theorem decide_0_iff (c0 c1 eps y : Int) :
    classify c0 c1 eps y = .DECIDE_0 ↔ y ≤ c0 + eps ∧ y < c1 - eps := by
  unfold classify
  constructor
  · intro h
    split at h
    · assumption
    · split at h <;> cases h
  · intro h
    simp [h]

/-- The two bands cannot hold together, so the second branch is exactly the dual. -/
theorem decide_1_iff (c0 c1 eps y : Int) :
    classify c0 c1 eps y = .DECIDE_1 ↔ c1 - eps ≤ y ∧ c0 + eps < y := by
  unfold classify
  constructor
  · intro h
    split at h
    · cases h
    · split at h
      · assumption
      · cases h
  · intro h1
    have h0 : ¬ (y ≤ c0 + eps ∧ y < c1 - eps) := by omega
    simp [h0, h1]

theorem abstain_iff (c0 c1 eps y : Int) :
    classify c0 c1 eps y = .ABSTAIN_NO_RULE ↔
      ¬ (y ≤ c0 + eps ∧ y < c1 - eps) ∧ ¬ (c1 - eps ≤ y ∧ c0 + eps < y) := by
  unfold classify
  constructor
  · intro h
    split at h
    · cases h
    · split at h
      · cases h
      · next h0 h1 =>
        exact ⟨h0, h1⟩
  · intro h
    simp [h.1, h.2]

/-- Under `c0 + 2 * eps < c1`, the closed left ray is `DECIDE_0`. -/
theorem left_ray_decide_0 (c0 c1 eps y : Int)
    (hsep : c0 + 2 * eps < c1) (hy : y ≤ c0 + eps) :
    classify c0 c1 eps y = .DECIDE_0 := by
  rw [decide_0_iff]
  constructor <;> omega

/-- A point strictly left of `c0 + eps` is `DECIDE_0` when `c0 + 2 * eps < c1`. -/
theorem far_left_decide_0 (c0 c1 eps y : Int)
    (hsep : c0 + 2 * eps < c1) (hy : y < c0 + eps) :
    classify c0 c1 eps y = .DECIDE_0 := by
  have hy' : y ≤ c0 + eps := by omega
  exact left_ray_decide_0 c0 c1 eps y hsep hy'

/-- Under `c0 + 2 * eps < c1`, the closed right ray is `DECIDE_1`. -/
theorem right_ray_decide_1 (c0 c1 eps y : Int)
    (hsep : c0 + 2 * eps < c1) (hy : c1 - eps ≤ y) :
    classify c0 c1 eps y = .DECIDE_1 := by
  rw [decide_1_iff]
  constructor <;> omega

/-- A reading strictly between the bands abstains. -/
theorem open_gap_abstains (c0 c1 eps y : Int)
    (hleft : c0 + eps < y) (hright : y < c1 - eps) :
    classify c0 c1 eps y = .ABSTAIN_NO_RULE := by
  rw [abstain_iff]
  constructor <;> omega

theorem far_left_under_separation :
    ((0 : Int) + 2 * 1 < 5) ∧ classify 0 5 1 (-100) = .DECIDE_0 := by
  decide

theorem branch_examples :
    classify 0 5 1 1 = .DECIDE_0 ∧
    classify 0 5 1 2 = .ABSTAIN_NO_RULE ∧
    classify 0 5 1 4 = .DECIDE_1 ∧
    classify 0 5 1 10 = .DECIDE_1 := by
  decide

end GrokCosmos

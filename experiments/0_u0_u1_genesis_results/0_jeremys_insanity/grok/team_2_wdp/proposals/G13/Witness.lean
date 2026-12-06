/-!
G13. A reading in `[c1 - eps, c0 + eps]` abstains.
Under `c0 + eps < c1 - eps` that interval is empty.

Abstain shape recomputed from `fm/lean/WitnessedDifference/WdpBatch6.lean` lines 83–92.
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

theorem overlap_abstains (c0 c1 eps y : Int)
    (hover_low : c1 - eps ≤ y) (hover_high : y ≤ c0 + eps) :
    classify c0 c1 eps y = .ABSTAIN_NO_RULE := by
  unfold classify
  have hnot0 : ¬ (y ≤ c0 + eps ∧ y < c1 - eps) := by omega
  have hnot1 : ¬ (c1 - eps ≤ y ∧ c0 + eps < y) := by omega
  simp [hnot0, hnot1]

theorem separation_mp (c0 c1 eps : Int) (h : c0 + eps < c1 - eps) :
    c0 + 2 * eps < c1 := by
  omega

theorem separation_mpr (c0 c1 eps : Int) (h : c0 + 2 * eps < c1) :
    c0 + eps < c1 - eps := by
  omega

theorem separation_iff (c0 c1 eps : Int) :
    c0 + eps < c1 - eps ↔ c0 + 2 * eps < c1 :=
  ⟨separation_mp c0 c1 eps, separation_mpr c0 c1 eps⟩

theorem overlap_empty (c0 c1 eps y : Int) (hsep : c0 + eps < c1 - eps) :
    ¬ (c1 - eps ≤ y ∧ y ≤ c0 + eps) := by
  omega

theorem overlap_empty_exists (c0 c1 eps : Int) (hsep : c0 + eps < c1 - eps) :
    ¬ ∃ y : Int, c1 - eps ≤ y ∧ y ≤ c0 + eps := by
  intro ⟨y, hy⟩
  exact overlap_empty c0 c1 eps y hsep hy

theorem overlap_example :
    let c0 : Int := 0
    let c1 : Int := 3
    let eps : Int := 2
    let y : Int := 1
    c1 - eps ≤ y ∧ y ≤ c0 + eps ∧
      classify c0 c1 eps y = .ABSTAIN_NO_RULE ∧
      classify c0 c1 eps 2 = .ABSTAIN_NO_RULE := by
  decide

theorem empty_overlap_example :
    ((0 : Int) + 1 < 5 - 1) ∧ ¬ ((5 - 1) ≤ (0 : Int) ∧ (0 : Int) ≤ 0 + 1) := by
  decide

theorem far_left_under_separation :
    ((0 : Int) + 2 * 1 < 5) ∧ classify 0 5 1 (-100) = .DECIDE_0 := by
  decide

end GrokCosmos

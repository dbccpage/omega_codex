import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.TraceOneElement

open scoped NNReal ENNReal

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

theorem t1_bound_thm (p : ℕ) [Fact p.Prime] {L : Type*} [Field L] [CharP L p]
    [PerfectRing L p] (G : Type*) [Group G] [Fintype G] [MulSemiringAction G L]
    [FaithfulSMul G L] (v : Valuation L ℝ≥0) (hv : ∀ (g : G) (x : L), v (g • x) = v x)
    (C₁ : ℝ≥0) (hC₁ : 1 < C₁) :
    ∃ α : WittVector p L, ∑ g : G, wAct p g α = 1 ∧ wAbs v 0 α ≤ (C₁ : ℝ≥0∞) ∧ α ∈ AA v :=
  exists_witt_trace_eq_one_wAbs_le p G v hv C₁ hC₁

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

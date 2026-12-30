import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.PolynomialGrowth.IntegralElementBounds

namespace AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PolynomialGrowth
open Polynomial Filter Topology

theorem entire_eq_polynomial_of_polynomial_growth (c : ℕ) : ∀ Φ : ℂ → ℂ, Differentiable ℂ Φ →
    (∃ C : ℝ, ∀ z : ℂ, ‖Φ z‖ ≤ C * (1 + ‖z‖) ^ c) → ∃ r : ℂ[X], ∀ z, Φ z = r.eval z := by
  induction c with
  | zero =>
    rintro Φ hΦ ⟨A, hC⟩
    obtain ⟨a, ha⟩ := hΦ.exists_const_forall_eq_of_bounded (by
      refine isBounded_iff_forall_norm_le.2 ⟨A, ?_⟩
      rintro _ ⟨z, rfl⟩
      simpa using hC z)
    exact ⟨Polynomial.C a, fun z => by simp [ha z]⟩
  | succ c ih =>
    rintro Φ hΦ ⟨A, hC⟩
    have hg : Differentiable ℂ (dslope Φ 0) := fun z =>
      ((Complex.differentiableOn_dslope Filter.univ_mem).2 hΦ.differentiableOn).differentiableAt
        Filter.univ_mem
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hg.continuous.continuousOn
    have hC0 : ‖Φ 0‖ ≤ A := by simpa using hC 0
    have hgb : ∀ z : ℂ, ‖dslope Φ 0 z‖ ≤ (max B 0 + 4 * A) * (1 + ‖z‖) ^ c := by
      intro z
      have t1 : 1 ≤ (1 + ‖z‖) ^ c := one_le_pow₀ (by linarith [norm_nonneg z])
      have hCn : 0 ≤ A := (norm_nonneg _).trans hC0
      rcases le_or_gt ‖z‖ 1 with hz | hz
      · have := hB z (by simpa using hz)
        nlinarith [le_max_left B 0, le_max_right B 0]
      · have h := sub_smul_dslope Φ 0 z
        rw [sub_zero, smul_eq_mul] at h
        have e1 : ‖z‖ * ‖dslope Φ 0 z‖ ≤ 2 * A * ((1 + ‖z‖) ^ c * (1 + ‖z‖)) := by
          rw [← norm_mul, h, ← pow_succ]
          have h2 : 1 ≤ (1 + ‖z‖) ^ (c + 1) := one_le_pow₀ (by linarith [norm_nonneg z])
          calc ‖Φ z - Φ 0‖ ≤ ‖Φ z‖ + ‖Φ 0‖ := norm_sub_le _ _
            _ ≤ A * (1 + ‖z‖) ^ (c + 1) + A * (1 + ‖z‖) ^ (c + 1) := by nlinarith [hC z]
            _ = _ := by ring
        have e2 : (1 + ‖z‖) * ‖dslope Φ 0 z‖ ≤ (1 + ‖z‖) * ((max B 0 + 4 * A) * (1 + ‖z‖) ^ c) := by
          have s1 : (1 + ‖z‖) * ‖dslope Φ 0 z‖ ≤ 2 * (‖z‖ * ‖dslope Φ 0 z‖) := by
            nlinarith [mul_nonneg (sub_nonneg.2 hz.le) (norm_nonneg (dslope Φ 0 z))]
          have s2 : 0 ≤ max B 0 * ((1 + ‖z‖) ^ c * (1 + ‖z‖)) :=
            mul_nonneg (le_max_right _ _) (by positivity)
          linarith [s1, e1, s2]
        exact le_of_mul_le_mul_left e2 (by linarith [norm_nonneg z])
    obtain ⟨r, hr⟩ := ih (dslope Φ 0) hg ⟨max B 0 + 4 * A, hgb⟩
    refine ⟨Polynomial.C (Φ 0) + X * r, fun z => ?_⟩
    have h := sub_smul_dslope Φ 0 z
    rw [sub_zero, smul_eq_mul, hr z] at h
    simp only [eval_add, eval_C, eval_mul, eval_X]
    linear_combination -h

end AbsoluteGrothendieck.CurveFundamentalGroupGenerators.PolynomialGrowth

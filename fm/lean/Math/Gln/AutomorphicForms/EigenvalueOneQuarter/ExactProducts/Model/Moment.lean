import Gln.AutomorphicForms.EigenvalueOneQuarter.ExactProducts.Model.LaplaceExpansion

open ValuedModule RankModule MetricLattice Filter Topology MeasureTheory Discrete Gaussian
open scoped NNReal CatZeroCone

noncomputable section

namespace ExactProducts

theorem exists_integral_exp_le {L : Type*} [CompleteMetricLattice L] (mass : val (⊤ : L) = 1)
    (x : RealFiltration L) {D : ℝ}
    (tails : ∀ r, |layerCakeIntegrand val x.step r| ≤ Real.exp (D - |r|)) (mean : x.mean = 0) :
    ∃ D' : ℝ, ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 / 2 →
      Integrable (fun a => Real.exp a * val ((ε • x).step a)) ∧
        ∫ a, Real.exp a * val ((ε • x).step a) ≤ 1 + ε ^ 2 * ‖x‖ ^ 2 / 2 + D' * ε ^ 3 := by
  let l := layerCakeIntegrand val x.step
  have first : Integrable l := x.integrable_layerCakeIntegrand_val
  obtain ⟨D', bound⟩ := exists_integral_exp_sub_one_mul_le (l := l) first.aestronglyMeasurable
    mul_layerCakeIntegrand_nonneg tails
  refine ⟨D', fun ε pos le => ?_⟩
  have pos' : (0 : ℝ) < ε := pos
  obtain ⟨int, bound⟩ := bound ε pos' (by exact_mod_cast le)
  have second : ∫ a, a * l a = ‖x‖ ^ 2 / 2 := by
    rw [EuclideanCone.norm_def, x.dist_zero_sq_eq_integral]
    ring
  have centred : ∫ a, l a = 0 := mean
  let g (a : ℝ) := (Real.exp (ε * a) - 1) * l a + l a
  have g_int : Integrable g := int.add first
  have unit : Integrable ((Set.Iic (0 : ℝ)).indicator Real.exp) :=
    (integrableOn_exp_Iic 0).integrable_indicator measurableSet_Iic
  have split : (fun a => Real.exp a * val ((ε • x).step a)) =
      fun a => (Set.Iic (0 : ℝ)).indicator Real.exp a + g (a / ε) := by
    funext a
    have cancel : ε * (a / ε) = a := mul_div_cancel₀ a pos'.ne'
    have sign : a / ε ≤ 0 ↔ a ≤ 0 := by rw [div_le_iff₀ pos', zero_mul]
    simp only [g, l, layerCakeIntegrand, RealFiltration.step_smul pos.ne', cancel, sign,
      Set.indicator_apply, Set.mem_Iic]
    split_ifs
    · rw [mass]
      ring
    · rw [CompleteMetricLattice.val_bot]
      ring
  have moved : Integrable fun a => g (a / ε) := g_int.comp_div pos'.ne'
  rw [split]
  refine ⟨unit.add moved, ?_⟩
  rw [integral_add unit moved, integral_indicator measurableSet_Iic, integral_exp_Iic_zero,
    Measure.integral_comp_div, abs_of_pos pos', smul_eq_mul, integral_add int first, centred]
  rw [second] at bound
  nlinarith [mul_le_mul_of_nonneg_left bound pos'.le]

end ExactProducts

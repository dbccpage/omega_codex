import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.GlobalGodementJacquet
import Gln.AutomorphicForms.GeneralLinear.Proofs.DeepCharacters.LaplaceIntegralHolomorphy

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorEntireFunctions
open GeneralLinearForms.Proofs₂.DeepCharacterEntireness

theorem main : GeneralLinearForms.ArchimedeanModels.DualLaplaceIntegralsEntire := by
  intro X _ μ F F' l m σ₀ hl hm hI hP
  have hIF : ∀ σ ≥ σ₀, Integrable (fun x => F x * exp (σ * l x)) μ := fun σ h => (hI σ h).1
  have hIF' : ∀ σ ≥ σ₀, Integrable (fun x => F' x * exp (σ * l x)) μ := fun σ h => (hI σ h).2
  have hA : MeasurableSet {x | 0 ≤ l x} := measurableSet_le measurable_const hl
  have hB : MeasurableSet {x | 0 < l x} := measurableSet_lt measurable_const hl
  have hC : MeasurableSet {x | l x < 0} := measurableSet_lt hl measurable_const
  have hD : MeasurableSet {x | l x ≤ 0} := measurableSet_le hl measurable_const
  obtain ⟨d1, b1⟩ := half μ F l hl {x | 0 ≤ l x} hA (fun x hx => hx) σ₀ hIF
  obtain ⟨d2, b2⟩ := half μ F' l hl {x | 0 < l x} hB (fun x hx => le_of_lt hx) σ₀ hIF'
  have fF : ∀ s : ℂ, σ₀ ≤ s.re → Integrable (fun x => F x * exp (s * l x)) μ := fun s hs =>
    integrable_mul_exp_of_re μ F l hl s (hIF _ hs)
  have fF' : ∀ s : ℂ, σ₀ ≤ s.re → Integrable (fun x => F' x * exp (s * l x)) μ := fun s hs =>
    integrable_mul_exp_of_re μ F' l hl s (hIF' _ hs)
  have hcm : ∀ w : ℂ, Measurable fun y : ℝ => exp (w * y) := fun w =>
    Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.measurable_ofReal)
  have P1 : ∀ s : ℂ, σ₀ ≤ s.re → ∫ x, {x | l x < 0}.indicator F x * exp (s * l x) ∂μ =
      ∫ x, {x | 0 < l x}.indicator F' x * exp (((m : ℂ) - s) * l x) ∂μ := by
    intro s hs
    have e1 : ∀ x : ℝ, ‖(Set.Iio (0:ℝ)).indicator (fun y : ℝ => exp (s * y)) x‖ ≤ Real.exp (s.re * x) := by
      intro x
      simp only [Set.indicator_apply, Set.mem_Iio]
      split_ifs with hx
      · rw [norm_exp_mul_ofReal₂]
      · rw [norm_zero]; positivity
    have e2 : ∀ x : ℝ, ‖(Set.Iio (0:ℝ)).indicator (fun y : ℝ => exp (s * y)) (-x)‖ * Real.exp (m * x) ≤
        Real.exp (max σ₀ (m - s.re) * x) := by
      intro x
      simp only [Set.indicator_apply, Set.mem_Iio]
      split_ifs with hx
      · rw [norm_exp_mul_ofReal₂, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h0 : 0 ≤ x := by linarith
        have h1 := mul_le_mul_of_nonneg_right (le_max_right σ₀ (m - s.re)) h0
        have h2 : s.re * -x + m * x = (m - s.re) * x := by ring
        rw [h2]; exact h1
      · rw [norm_zero, zero_mul]; positivity
    have h := hP _ ((hcm s).indicator measurableSet_Iio) ⟨s.re, hs, e1⟩ ⟨max σ₀ (m - s.re), le_max_left _ _, e2⟩
    calc ∫ x, {x | l x < 0}.indicator F x * exp (s * l x) ∂μ
        = ∫ x, F x * (Set.Iio (0:ℝ)).indicator (fun y : ℝ => exp (s * y)) (l x) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iio]
          split_ifs <;> simp
      _ = _ := h
      _ = _ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iio]
          split_ifs with h1 h2 h2
          · rw [← Complex.exp_add]; congr 2; push_cast; ring
          · exfalso; exact h2 (by linarith)
          · exfalso; exact h1 (by linarith)
          · simp
  have P2 : ∀ s : ℂ, σ₀ ≤ s.re → ∫ x, {x | 0 ≤ l x}.indicator F x * exp (((m : ℂ) - s) * l x) ∂μ =
      ∫ x, {x | l x ≤ 0}.indicator F' x * exp (s * l x) ∂μ := by
    intro s hs
    have e1 : ∀ x : ℝ, ‖(Set.Ici (0:ℝ)).indicator (fun y : ℝ => exp (((m : ℂ) - s) * y)) x‖ ≤
        Real.exp (max σ₀ (m - s.re) * x) := by
      intro x
      simp only [Set.indicator_apply, Set.mem_Ici]
      split_ifs with hx
      · rw [norm_exp_mul_ofReal₂]
        apply Real.exp_le_exp.mpr
        simp only [Complex.sub_re, Complex.ofReal_re]
        exact mul_le_mul_of_nonneg_right (le_max_right σ₀ (m - s.re)) hx
      · rw [norm_zero]; positivity
    have e2 : ∀ x : ℝ, ‖(Set.Ici (0:ℝ)).indicator (fun y : ℝ => exp (((m : ℂ) - s) * y)) (-x)‖ * Real.exp (m * x) ≤
        Real.exp (s.re * x) := by
      intro x
      simp only [Set.indicator_apply, Set.mem_Ici]
      split_ifs with hx
      · rw [norm_exp_mul_ofReal₂, ← Real.exp_add]
        apply le_of_eq; congr 1
        simp only [Complex.sub_re, Complex.ofReal_re]; ring
      · rw [norm_zero, zero_mul]; positivity
    have h := hP _ ((hcm _).indicator measurableSet_Ici) ⟨max σ₀ (m - s.re), le_max_left _ _, e1⟩ ⟨s.re, hs, e2⟩
    calc ∫ x, {x | 0 ≤ l x}.indicator F x * exp (((m : ℂ) - s) * l x) ∂μ
        = ∫ x, F x * (Set.Ici (0:ℝ)).indicator (fun y : ℝ => exp (((m : ℂ) - s) * y)) (l x) ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ici]
          split_ifs <;> simp
      _ = _ := h
      _ = _ := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ici]
          split_ifs with h1 h2 h2
          · rw [← Complex.exp_add]; congr 2; push_cast; ring
          · exfalso; exact h2 (by linarith)
          · exfalso; exact h1 (by linarith)
          · simp
  have iC : ∀ s : ℂ, σ₀ ≤ s.re → Integrable (fun x => {x | l x < 0}.indicator F x * exp (s * l x)) μ := by
    intro s hs
    refine ((fF s hs).indicator hC).congr (Eventually.of_forall fun x => ?_)
    simp only [Set.indicator_apply]; split_ifs <;> simp
  have iD : ∀ s : ℂ, σ₀ ≤ s.re → Integrable (fun x => {x | l x ≤ 0}.indicator F' x * exp (s * l x)) μ := by
    intro s hs
    refine ((fF' s hs).indicator hD).congr (Eventually.of_forall fun x => ?_)
    simp only [Set.indicator_apply]; split_ifs <;> simp
  refine ⟨fun s => ∫ x, {x | 0 ≤ l x}.indicator F x * exp (s * l x) ∂μ +
      ∫ x, {x | 0 < l x}.indicator F' x * exp (((m : ℂ) - s) * l x) ∂μ,
    d1.add (d2.comp ((differentiable_const _).sub differentiable_id)), fun s hs => ⟨?_, ?_⟩, ?_⟩
  · beta_reduce
    rw [← P1 s hs, ← integral_add ((b1 s.re hs s le_rfl).1) (iC s hs)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with h1 h2 <;> first | (exfalso; linarith) | ring
  · beta_reduce
    rw [P2 s hs, sub_sub_cancel, add_comm, ← integral_add ((b2 s.re hs s le_rfl).1) (iD s hs)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with h1 h2 <;> first | (exfalso; linarith) | ring
  · intro σ hσ s hs
    have h1 : s.re ≤ σ := by have := le_abs_self s.re; linarith
    have h2 : ((m : ℂ) - s).re ≤ σ := by
      simp only [Complex.sub_re, Complex.ofReal_re]; have := neg_abs_le s.re; linarith
    exact (norm_add_le _ _).trans (add_le_add (b1 σ hσ s h1).2 (b2 σ hσ _ h2).2)

end GeneralLinearForms.Proofs₂.GammaFactorEntireFunctions

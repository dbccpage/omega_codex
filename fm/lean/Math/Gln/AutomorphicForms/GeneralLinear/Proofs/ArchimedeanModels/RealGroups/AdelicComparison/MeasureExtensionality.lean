import Mathlib

open MeasureTheory Set
open scoped ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicComparisonZetaIntegral

theorem lint_fin {α : Type} [MeasurableSpace α] : ∀ (m : ℕ) (μ : Fin m → Measure α) [∀ i, SigmaFinite (μ i)] (f : Fin m → α → ℝ≥0∞),
    (∀ i, Measurable (f i)) → ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  intro m
  induction m with
  | zero => intro μ _ f _; simp
  | succ m ih =>
    intro μ _ f hf
    have mp := measurePreserving_piFinSuccAbove (α := fun _ : Fin (m + 1) => α) μ 0
    have hg2 : Measurable fun y : Fin m → α => ∏ j, f (Fin.succ j) (y j) :=
      Finset.measurable_prod _ fun j _ => (hf _).comp (measurable_pi_apply j)
    have hg : Measurable fun z : α × (Fin m → α) => f 0 z.1 * ∏ j, f (Fin.succ j) (z.2 j) :=
      ((hf 0).comp measurable_fst).mul (hg2.comp measurable_snd)
    have e1 : (fun x : Fin (m + 1) → α => ∏ i, f i (x i)) =
        fun x => (fun z : α × (Fin m → α) => f 0 z.1 * ∏ j, f (Fin.succ j) (z.2 j)) (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) 0 x) := by
      funext x
      rw [Fin.prod_univ_succ]
      rfl
    rw [e1, mp.lintegral_comp hg]
    simp only [Fin.zero_succAbove]
    rw [lintegral_prod_mul (hf 0).aemeasurable hg2.aemeasurable, ih (fun j => μ (Fin.succ j)) (fun j => f (Fin.succ j)) (fun j => hf _), Fin.prod_univ_succ]

theorem lint_pi {ι α : Type} [Fintype ι] [MeasurableSpace α] (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] (f : ι → α → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) : ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have mp := measurePreserving_piCongrLeft (α := fun _ : ι => α) μ e
  have hG : Measurable fun y : ι → α => ∏ i, f i (y i) := Finset.measurable_prod _ fun j _ => (hf _).comp (measurable_pi_apply j)
  rw [← mp.lintegral_comp hG, ← Equiv.prod_comp e, ← lint_fin _ (fun a => μ (e a)) (fun a => f (e a)) fun a => hf _]
  refine lintegral_congr fun x => ?_
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

theorem pi_wd {ι α : Type} [Fintype ι] [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] (f : α → ℝ≥0) (hf : Measurable f) :
    (Measure.pi fun _ : ι => μ.withDensity fun x => (f x : ℝ≥0∞)) = (Measure.pi fun _ : ι => μ).withDensity fun x => ((∏ i, f (x i) : ℝ≥0) : ℝ≥0∞) := by
  have : SigmaFinite (μ.withDensity fun x => (f x : ℝ≥0∞)) := SigmaFinite.withDensity f
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  simp only [ENNReal.ofNNReal_finsetProd]
  rw [lint_pi (fun i => μ.restrict (s i)) (fun _ x => (f x : ℝ≥0∞)) fun _ => hf.coe_nnreal_ennreal]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i)]

theorem meas_eq {α : Type} [MeasurableSpace α] (ν ν' : Measure α)
    (h : ∀ F : α → ℂ, (Integrable F ν ↔ Integrable F ν') ∧ ∫ x, F x ∂ν = ∫ x, F x ∂ν') : ν = ν' := by
  ext S hS
  obtain ⟨h1, h2⟩ := h (S.indicator fun _ => (1 : ℂ))
  rw [integrable_indicator_iff hS, integrable_indicator_iff hS, integrableOn_const_iff, integrableOn_const_iff] at h1
  rw [integral_indicator hS, integral_indicator hS, setIntegral_const, setIntegral_const] at h2
  simp only [enorm_one, one_ne_zero, false_or] at h1
  by_cases hf : ν S < ∞
  · have hf' := h1.1 hf
    have h3 : ν.real S = ν'.real S := by simpa using h2
    exact (ENNReal.toReal_eq_toReal_iff' hf.ne hf'.ne).1 h3
  · have hf' : ¬ ν' S < ∞ := fun h => hf (h1.2 h)
    rw [not_lt, top_le_iff] at hf hf'
    rw [hf, hf']

end GeneralLinearForms.Proofs₂.AdelicComparisonZetaIntegral

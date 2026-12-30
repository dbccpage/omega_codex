import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.VerticalStrips.HolomorphicIntegral

open MeasureTheory Complex Filter
open scoped Topology ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.HolomorphicMeanGluing

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

def wI (ν : Measure X) (β : X → ℝ) (Wf : ℂ → X → ℂ) (z : ℂ) : ℂ := ∫ t, Wf z t * (β t : ℂ) ∂ν

variable {ν : Measure X} {β : X → ℝ} {Wf : ℂ → X → ℂ}

theorem int_b (hi : ∫ x, β x ∂ν = 1) : Integrable β ν := by
  by_contra h
  rw [integral_undef h] at hi
  exact zero_ne_one hi

theorem ms0 (hm : Measurable β) : MeasurableSet {t | β t ≠ 0} := (hm (measurableSet_singleton 0)).compl

theorem aestronglyMeasurable_indicator_support (hm : Measurable β) (μ : Measure X) {f : X → ℂ} (cont : ContinuousOn f {t | β t ≠ 0}) :
    AEStronglyMeasurable ({t | β t ≠ 0}.indicator f) μ :=
  (aestronglyMeasurable_indicator_iff (ms0 hm)).2 (cont.aestronglyMeasurable (ms0 hm))

theorem ind_mul (f : X → ℂ) (t : X) : {t | β t ≠ 0}.indicator f t * (β t : ℂ) = f t * (β t : ℂ) := by
  by_cases h : β t = 0
  · simp [h]
  · rw [Set.indicator_of_mem (show t ∈ {t | β t ≠ 0} from h)]

theorem integ (hm : Measurable β) (h0 : ∀ x, 0 ≤ β x) (hi : ∫ x, β x ∂ν = 1) {f : X → ℂ} (cont : ContinuousOn f {t | β t ≠ 0})
    {B : ℝ} (hB : ∀ t, β t ≠ 0 → ‖f t‖ ≤ B) : Integrable (fun t => f t * (β t : ℂ)) ν := by
  refine Integrable.mono' ((int_b hi).const_mul B) ?_ (ae_of_all _ fun t => ?_)
  · have := (aestronglyMeasurable_indicator_support hm ν cont).mul (Complex.measurable_ofReal.comp hm).aestronglyMeasurable
    refine this.congr (ae_of_all _ fun t => ?_)
    exact ind_mul f t
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 t)]
    by_cases h : β t = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (hB t h) (h0 t)

theorem nrm (h0 : ∀ x, 0 ≤ β x) (hi : ∫ x, β x ∂ν = 1) {f : X → ℂ}
    {B : ℝ} (hB : ∀ t, β t ≠ 0 → ‖f t‖ ≤ B) : ‖∫ t, f t * (β t : ℂ) ∂ν‖ ≤ B := by
  have := norm_integral_le_of_norm_le (f := fun t => f t * (β t : ℂ)) ((int_b hi).const_mul B) (ae_of_all _ fun t => ?_)
  · rwa [integral_const_mul, hi, mul_one] at this
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 t)]
    by_cases h : β t = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_right (hB t h) (h0 t)

theorem weightedMean_bounded_on_strip (h0 : ∀ x, 0 ≤ β x) (hi : ∫ x, β x ∂ν = 1)
    (bd : ∀ R : ℝ, ∃ B, ∀ (z : ℂ) t, |z.re| ≤ R → β t ≠ 0 → ‖Wf z t‖ ≤ B) (R : ℝ) : ∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖wI ν β Wf z‖ ≤ B := by
  obtain ⟨B, hB⟩ := bd R
  exact ⟨B, fun z hz => nrm h0 hi fun t ht => hB z t hz ht⟩

theorem norm_weightedMean_sub_le (hm : Measurable β) (h0 : ∀ x, 0 ≤ β x) (hi : ∫ x, β x ∂ν = 1) (z : ℂ) (cont : ContinuousOn (Wf z) {t | β t ≠ 0})
    (v : ℂ) (δ : ℝ) (h : ∀ t, β t ≠ 0 → ‖Wf z t - v‖ ≤ δ) : ‖wI ν β Wf z - v‖ ≤ δ := by
  have i1 : Integrable (fun t => Wf z t * (β t : ℂ)) ν := integ hm h0 hi cont (B := δ + ‖v‖) fun t ht => by
    have := norm_add_le (Wf z t - v) v
    rw [sub_add_cancel] at this
    linarith [h t ht]
  have i2 : Integrable (fun t => v * (β t : ℂ)) ν := (int_b hi).ofReal.const_mul v
  have e : wI ν β Wf z - v = ∫ t, (Wf z t - v) * (β t : ℂ) ∂ν := by
    have : ∫ t, v * (β t : ℂ) ∂ν = v := by rw [integral_const_mul, integral_complex_ofReal, hi]; simp
    unfold wI
    conv_lhs => rw [← this]
    rw [← integral_sub i1 i2]
    congr 1; funext t; ring
  rw [e]
  exact nrm h0 hi h

theorem differentiable_weightedMean (hm : Measurable β) (h0 : ∀ x, 0 ≤ β x) (hi : ∫ x, β x ∂ν = 1)
    (ent : ∀ t, β t ≠ 0 → Differentiable ℂ fun z => Wf z t)
    (bd : ∀ R : ℝ, ∃ B, ∀ (z : ℂ) t, |z.re| ≤ R → β t ≠ 0 → ‖Wf z t‖ ≤ B)
    (cont : ∀ z, ContinuousOn (Wf z) {t | β t ≠ 0}) : Differentiable ℂ (wI ν β Wf) := by
  set μ : Measure X := ν.withDensity fun x => ((β x).toNNReal : ℝ≥0∞) with hμ
  have fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have := ofReal_integral_eq_lintegral_ofReal (int_b hi) (ae_of_all _ h0)
    show ∫⁻ x, ENNReal.ofReal (β x) ∂ν < ⊤
    rw [← this]; exact ENNReal.ofReal_lt_top
  have e : wI ν β Wf = fun z => ∫ t, {t | β t ≠ 0}.indicator (Wf z) t ∂μ := by
    funext z
    rw [hμ, integral_withDensity_eq_integral_smul hm.real_toNNReal]
    unfold wI
    congr 1; funext t
    rw [NNReal.smul_def, Real.coe_toNNReal _ (h0 t), Complex.real_smul, mul_comm _ (Set.indicator _ _ _), ind_mul]
  intro z0
  obtain ⟨B, hB⟩ := bd (|z0.re| + 1)
  have hU : IsOpen {z : ℂ | |z.re| < |z0.re| + 1} := isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have B0 : 0 ≤ B ∨ ∀ t, β t = 0 := by
    by_cases h : ∀ t, β t = 0
    · exact Or.inr h
    · push Not at h
      obtain ⟨t, ht⟩ := h
      exact Or.inl ((norm_nonneg _).trans (hB z0 t (by linarith) ht))
  have := HolomorphicFourierStep.hol_int μ _ hU (fun z => {t | β t ≠ 0}.indicator (Wf z)) (max B 0) (fun z _ => aestronglyMeasurable_indicator_support hm μ (cont z))
    (ae_of_all _ fun t z hz => ?_) (fun t => ?_)
  · rw [e]
    exact (this z0 (by show |z0.re| < |z0.re| + 1; linarith)).differentiableAt (hU.mem_nhds (by show |z0.re| < |z0.re| + 1; linarith))
  · by_cases h : β t = 0
    · rw [Set.indicator_of_notMem (by simpa using h)]; simp
    · rw [Set.indicator_of_mem (show t ∈ {t | β t ≠ 0} from h)]
      exact (hB z t (le_of_lt hz) h).trans (le_max_left _ _)
  · by_cases h : β t = 0
    · have : (fun z => {t | β t ≠ 0}.indicator (Wf z) t) = fun _ => 0 := by
        funext z; rw [Set.indicator_of_notMem (by simpa using h)]
      rw [this]; exact differentiableOn_const _
    · have : (fun z => {t | β t ≠ 0}.indicator (Wf z) t) = fun z => Wf z t := by
        funext z; rw [Set.indicator_of_mem (show t ∈ {t | β t ≠ 0} from h)]
      rw [this]; exact (ent t h).differentiableOn

end GeneralLinearForms.Proofs₂.HolomorphicMeanGluing

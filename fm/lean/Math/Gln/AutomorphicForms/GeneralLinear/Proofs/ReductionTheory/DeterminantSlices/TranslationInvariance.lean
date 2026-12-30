import Gln.AutomorphicForms.GeneralLinear.ReductionTheory.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SliceTranslationInvariance
open GeneralLinearForms.ReductionTheory

theorem real_part {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) (F : X → ℂ) (F' : Y → ℂ)
    (c : ℝ) (hc : 0 < c)
    (H : ∀ h : ℂ → ℝ≥0∞, Measurable h → h 0 = 0 → ∫⁻ x, h (F x) ∂μ = ENNReal.ofReal c * ∫⁻ y, h (F' y) ∂ν)
    (φ : ℂ → ℝ) (hφ : Measurable φ) (h0 : φ 0 = 0) (i1 : Integrable (fun x => φ (F x)) μ) (i2 : Integrable (fun y => φ (F' y)) ν) :
    ∫ x, φ (F x) ∂μ = c * ∫ y, φ (F' y) ∂ν := by
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part i1, integral_eq_lintegral_pos_part_sub_lintegral_neg_part i2,
    H (fun z => ENNReal.ofReal (φ z)) hφ.ennreal_ofReal (by simp [h0]),
    H (fun z => ENNReal.ofReal (-φ z)) hφ.neg.ennreal_ofReal (by simp [h0]),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le]
  ring

theorem main : St_trans := by
  intro X Y _ _ μ ν F F' c hc hF hF' H
  have hi : Integrable F μ ↔ Integrable F' ν := by
    have h1 := H (fun z => ‖z‖ₑ) measurable_enorm (by simp)
    have hc' : ENNReal.ofReal c ≠ 0 := by simpa using hc
    constructor
    · intro h
      refine ⟨hF'.aestronglyMeasurable, ?_⟩
      have h2 : ∫⁻ x, ‖F x‖ₑ ∂μ < ⊤ := h.2
      rw [h1] at h2
      exact lt_top_iff_ne_top.2 fun e => by
        rw [show ∫⁻ y, ‖F' y‖ₑ ∂ν = ⊤ from e, ENNReal.mul_top hc'] at h2; exact lt_irrefl _ h2
    · intro h
      refine ⟨hF.aestronglyMeasurable, ?_⟩
      have h2 : ∫⁻ y, ‖F' y‖ₑ ∂ν < ⊤ := h.2
      show ∫⁻ x, ‖F x‖ₑ ∂μ < ⊤
      rw [h1]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2
  refine ⟨hi, ?_⟩
  by_cases h : Integrable F μ
  · have h' := hi.1 h
    have a := real_part μ ν F F' c hc H Complex.re Complex.measurable_re rfl h.re h'.re
    have b := real_part μ ν F F' c hc H Complex.im Complex.measurable_im rfl h.im h'.im
    have e1 := integral_re_add_im h
    have e2 := integral_re_add_im h'
    simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, RCLike.I_to_complex, Complex.coe_algebraMap] at e1 e2
    rw [← e1, ← e2, a, b]; push_cast; ring
  · rw [integral_undef h, integral_undef (fun h' => h (hi.2 h'))]; simp

end GeneralLinearForms.Proofs₂.SliceTranslationInvariance

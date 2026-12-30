import Mathlib

open MeasureTheory Measure Set
open scoped ENNReal

namespace GeneralLinearForms.Proofs₂.UnipotentInvariantMeasure

variable {G : Type*} [MeasurableSpace G] [Group G] [MeasurableMul₂ G] [MeasurableInv G]
  (μ' ν' : Measure G) [SFinite μ'] [SigmaFinite ν'] [IsMulLeftInvariant μ'] [IsMulLeftInvariant ν'] {s : Set G}

theorem ae_lt (h2s : ν' s ≠ 0) (h3s : ν' s ≠ ∞) : ∀ᵐ x ∂μ', ν' ((fun y => y * x) ⁻¹' s) < ∞ := by
  refine (ae_measure_preimage_mul_right_lt_top ν' ν' h3s).filter_mono ?_
  refine (absolutelyContinuous_of_isMulLeftInvariant μ' ν' ?_).ae_le
  refine mt ?_ h2s
  intro hν
  rw [hν, Measure.coe_zero, Pi.zero_apply]

theorem lint_div (sm : MeasurableSet s) (h2s : ν' s ≠ 0) (h3s : ν' s ≠ ∞) (f : G → ℝ≥0∞) (hf : Measurable f) :
    (μ' s * ∫⁻ y, f y⁻¹ / ν' ((· * y⁻¹) ⁻¹' s) ∂ν') = ∫⁻ x, f x ∂μ' := by
  set g := fun y => f y⁻¹ / ν' ((fun x => x * y⁻¹) ⁻¹' s)
  have hg : Measurable g :=
    (hf.comp measurable_inv).div ((measurable_measure_mul_right ν' sm).comp measurable_inv)
  simp_rw [measure_mul_lintegral_eq μ' ν' sm g hg, g, inv_inv]
  refine lintegral_congr_ae ?_
  refine (ae_lt μ' ν' h2s h3s).mono fun x hx => ?_
  simp_rw [ENNReal.mul_div_cancel (measure_mul_right_ne_zero ν' h2s _) hx.ne]

theorem uniq (sm : MeasurableSet s) (h2s : ν' s ≠ 0) (h3s : ν' s ≠ ∞) : μ' = (μ' s / ν' s) • ν' := by
  ext t ht
  have h1 := lint_div ν' ν' sm h2s h3s (t.indicator fun _ => 1) (measurable_const.indicator ht)
  have h2 := lint_div μ' ν' sm h2s h3s (t.indicator fun _ => 1) (measurable_const.indicator ht)
  rw [lintegral_indicator ht, setLIntegral_one] at h1 h2
  have h3 : μ' s * ν' t = ν' s * μ' t := by rw [← h1, mul_left_comm, h2]
  rw [Measure.smul_apply, smul_eq_mul, mul_comm, ← mul_div_assoc, mul_comm, h3, mul_div_assoc, ENNReal.mul_div_cancel h2s h3s]

end GeneralLinearForms.Proofs₂.UnipotentInvariantMeasure

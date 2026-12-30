import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinKernels

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HaarMeasureScaling₂
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : St_sc := by
  intro 𝕜 _ _ _ μ hμ a ha
  have : FiniteDimensional ℝ 𝕜 := FiniteDimensional.rclike_to_real
  have hν : (μ.map (a * ·)).IsAddHaarMeasure :=
    AddEquiv.isAddHaarMeasure_map μ (AddAut.mulLeft (Units.mk0 a ha)) (continuous_const_mul a)
      (continuous_const_mul a⁻¹)
  have h1 := Measure.isAddLeftInvariant_eq_smul (μ.map (a * ·)) μ
  have hp : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hpre : (a * ·) ⁻¹' (Metric.ball (0 : 𝕜) 1) = Metric.ball (0 : 𝕜) ‖a‖⁻¹ := by
    ext x
    simp only [mem_preimage, mem_ball_zero_iff, norm_mul]
    rw [← one_div, lt_div_iff₀ hp, mul_comm]
  have h2 : (μ.map (a * ·)) (Metric.ball (0 : 𝕜) 1)
      = ENNReal.ofReal (md a)⁻¹ * μ (Metric.ball (0 : 𝕜) 1) := by
    rw [Measure.map_apply (continuous_const_mul a).measurable Metric.isOpen_ball.measurableSet,
      hpre, Measure.addHaar_ball_of_pos μ 0 (inv_pos.mpr hp), inv_pow]
    rfl
  have h3 : (μ.map (a * ·)) (Metric.ball (0 : 𝕜) 1)
      = (Measure.addHaarScalarFactor (μ.map (a * ·)) μ : ℝ≥0∞) * μ (Metric.ball (0 : 𝕜) 1) := by
    conv_lhs => rw [h1]
    rfl
  have h0 : μ (Metric.ball (0 : 𝕜) 1) ≠ 0 := (Metric.measure_ball_pos μ 0 one_pos).ne'
  have ht : μ (Metric.ball (0 : 𝕜) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h4 := (ENNReal.mul_left_inj h0 ht).mp (h3.symm.trans h2)
  rw [h1, ← h4]
  rfl

end GeneralLinearForms.Proofs₂.HaarMeasureScaling₂

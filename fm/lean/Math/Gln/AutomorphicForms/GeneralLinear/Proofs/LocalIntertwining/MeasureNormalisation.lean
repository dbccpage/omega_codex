import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.WhittakerFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningMeasureNormalisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LocalIntertwining

theorem main : GodementJacquet.AdicCompletionProperMeasure → St_m1 := by
  intro h k _ _ v
  obtain ⟨hP, ⟨μ₀, hμ⟩, -⟩ := h k v
  have e : {y : v.adicCompletion k | ‖y‖ ≤ 1} = Metric.closedBall 0 1 := by
    ext y; simp [Metric.mem_closedBall, dist_eq_norm]
  have hc : IsCompact {y : v.adicCompletion k | ‖y‖ ≤ 1} := by rw [e]; exact isCompact_closedBall 0 1
  have h1 : μ₀ {y : v.adicCompletion k | ‖y‖ ≤ 1} ≠ ⊤ := hc.measure_lt_top.ne
  have h0 : μ₀ {y : v.adicCompletion k | ‖y‖ ≤ 1} ≠ 0 := by
    have hb : 0 < μ₀ (Metric.ball (0 : v.adicCompletion k) 1) := Metric.isOpen_ball.measure_pos μ₀ ⟨0, by simp⟩
    have hs : Metric.ball (0 : v.adicCompletion k) 1 ⊆ {y | ‖y‖ ≤ 1} := by rw [e]; exact Metric.ball_subset_closedBall
    exact (lt_of_lt_of_le hb (measure_mono hs)).ne'
  refine ⟨(μ₀ {y : v.adicCompletion k | ‖y‖ ≤ 1})⁻¹ • μ₀, Measure.IsAddHaarMeasure.smul μ₀ (ENNReal.inv_ne_zero.2 h1) (ENNReal.inv_ne_top.2 h0), ?_⟩
  show ((μ₀ {y : v.adicCompletion k | ‖y‖ ≤ 1})⁻¹ • μ₀) {y | ‖y‖ ≤ 1} = 1
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]

end GeneralLinearForms.Proofs₂.IntertwiningMeasureNormalisation

import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.HaarModulus.PrincipalIdeles

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal NNReal Topology Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdelicHaarModulus
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k]

def LocalNormHom₂ (w : Pl k) : (Ad k)ˣ →* ℝ where
  toFun a := ‖pv w a.val‖
  map_one' := by simp
  map_mul' a b := by simp

theorem integral_adele_inv_smul_iff_of_Nw_eq_one (a : (Ad k)ˣ) (h : ∀ v, LocalNormHom₂ v a = 1) (x : Ad k) : IsIntegralAdele₂ (a⁻¹ • x) ↔ IsIntegralAdele₂ x := by
  refine forall_congr' fun v => ?_
  have : ‖pv v (a⁻¹ • x)‖ = LocalNormHom₂ v a⁻¹ * ‖pv v x‖ := by
    rw [Units.smul_def, smul_eq_mul, map_mul, norm_mul]; rfl
  rw [this, map_inv, h v]; simp

theorem nrm_pos (a : (Ad k)ˣ) : 0 < mixedEmbedding.norm (pinf a.val) := by
  refine lt_of_le_of_ne (mixedEmbedding.norm_nonneg _) (Ne.symm ?_)
  exact ((a.isUnit.map pinf).map mixedEmbedding.norm).ne_zero

theorem exp_ln_eq_norm_pinf_of_Nw_eq_one (a : (Ad k)ˣ) (h : ∀ v, LocalNormHom₂ v a = 1) : Real.exp (ln a) = mixedEmbedding.norm (pinf a.val) := by
  have : ∏ᶠ v, ‖pv v a.val‖ = 1 := by
    exact (finprod_congr h).trans finprod_one
  rw [ln, this, mul_one, Real.exp_log (nrm_pos a)]

variable [AdeleTopologyProperties k]

theorem dc_unit_idele [(muA k).IsAddHaarMeasure] (hc : Continuous (pinf (k := k))) (c : ℝ) (c0 : 0 < c)
    (hμ : ((muA k).restrict {x | IsIntegralAdele₂ x}).map pinf = ENNReal.ofReal c • (volume : Measure (EE k)))
    (a : (Ad k)ˣ) (h : ∀ v, LocalNormHom₂ v a = 1) : (dc a : ℝ) = mixedEmbedding.norm (pinf a.val) := by
  have ms : ∀ U : Set (EE k), MeasurableSet U → muA k (pinf ⁻¹' U ∩ {x | IsIntegralAdele₂ x}) = ENNReal.ofReal c * volume U := by
    intro U hU
    rw [← Measure.restrict_apply (hc.measurable hU), ← Measure.map_apply hc.measurable hU, hμ, Measure.smul_apply, smul_eq_mul]
  set U : Set (EE k) := Metric.ball 0 1 with hUd
  have hU : MeasurableSet U := measurableSet_ball
  set U' : Set (EE k) := (fun y => pinf (a⁻¹).val * y) ⁻¹' U with hU'd
  have hU' : MeasurableSet U' := (by fun_prop : Continuous fun y : EE k => pinf (a⁻¹).val * y).measurable hU
  have i1 : pinf (a⁻¹).val * pinf a.val = 1 := by rw [← map_mul]; simp
  have i2 : pinf a.val * pinf (a⁻¹).val = 1 := by rw [← map_mul]; simp
  have e1 : U' = (pinf a.val * ·) '' U := by
    symm
    refine congrFun (Set.image_eq_preimage_of_inverse (fun y => ?_) (fun y => ?_)) U
    · show pinf (a⁻¹).val * (pinf a.val * y) = y
      rw [← mul_assoc, i1, one_mul]
    · show pinf a.val * (pinf (a⁻¹).val * y) = y
      rw [← mul_assoc, i2, one_mul]
  have e2 : a • (pinf ⁻¹' U ∩ {x : Ad k | IsIntegralAdele₂ x}) = pinf ⁻¹' U' ∩ {x | IsIntegralAdele₂ x} := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    refine and_congr ?_ (integral_adele_inv_smul_iff_of_Nw_eq_one a h x)
    show pinf (a⁻¹ • x) ∈ U ↔ pinf (a⁻¹).val * pinf x ∈ U
    rw [Units.smul_def, smul_eq_mul, map_mul]
  have v0 : volume U ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
  have v1 : volume U ≠ ∞ := measure_ball_lt_top.ne
  have := distribHaarChar_eq_of_measure_smul_eq_mul (μ := muA k) (g := a) (s := pinf ⁻¹' U ∩ {x : Ad k | IsIntegralAdele₂ x})
    (r := Real.toNNReal (mixedEmbedding.norm (pinf a.val)))
    (by rw [ms U hU]; exact mul_ne_zero (by simpa using c0) v0)
    (by rw [ms U hU]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top v1)
    (by rw [e2, ms U' hU', ms U hU, e1, vol_mul]
        show _ = ENNReal.ofReal _ * _
        ring)
  show ((distribHaarChar (Ad k) a : ℝ≥0) : ℝ) = _
  rw [this, Real.coe_toNNReal _ (nrm_pos a).le]

end GeneralLinearForms.Proofs₂.AdelicHaarModulus

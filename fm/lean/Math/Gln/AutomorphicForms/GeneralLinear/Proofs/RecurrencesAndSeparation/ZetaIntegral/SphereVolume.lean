import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.SchwartzBruhatInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.Recurrences.Rationality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.ZetaIntegralSphereVolume
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.Proofs₂.RecurrenceRationality GeneralLinearForms.Proofs₂.RecurrenceTranslateAction

variable {k : Type} [Field k] [NumberField k] {v : Pl k}

theorem measurableSet_norm_le₂ (r : ℝ) : MeasurableSet {x : v.adicCompletion k | ‖x‖ ≤ r} := (isClosed_le continuous_norm continuous_const).measurableSet

theorem vol_ball (Bs : AdeleComponentProperties k) (lcF : GodementJacquet.AdicCompletionProperMeasure) (μ : Measure (v.adicCompletion k)) [hμ : μ.IsAddHaarMeasure] {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (m : ℕ) :
    μ {x | ‖x‖ ≤ q v ^ (-(m : ℤ))} = ENNReal.ofReal (q v ^ (-(m : ℤ))) * μ {x | ‖x‖ ≤ 1} := by
  have hq := q_gt v
  have q0 : (0 : ℝ) < q v := by linarith
  have nϖ : ‖ϖ.val‖ = (q v)⁻¹ := by rw [((Bs.nrm v ϖ.val).2.1 1).1 hϖ, _root_.zpow_neg, zpow_one]
  have a0 : ((ϖ ^ m)⁻¹ : (v.adicCompletion k)ˣ).val ≠ 0 := Units.ne_zero _
  have na : ‖((ϖ ^ m)⁻¹ : (v.adicCompletion k)ˣ).val‖ = q v ^ m := by
    rw [Units.val_inv_eq_inv_val, norm_inv, Units.val_pow_eq_pow_val, norm_pow, nϖ, inv_pow, inv_inv]
  have sc := ((lcF k v).2.2 μ hμ).2.1 _ a0
  have e : {x : v.adicCompletion k | ‖x‖ ≤ q v ^ (-(m : ℤ))} = (fun x => ((ϖ ^ m)⁻¹ : (v.adicCompletion k)ˣ).val * x) ⁻¹' {x | ‖x‖ ≤ 1} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_preimage, norm_mul, na, _root_.zpow_neg, zpow_natCast]
    rw [← one_div, le_div_iff₀' (pow_pos q0 m)]
  rw [e, ← Measure.map_apply (continuous_const_mul _).measurable (measurableSet_norm_le₂ 1), sc, Measure.smul_apply, smul_eq_mul, na, _root_.zpow_neg, zpow_natCast]

theorem sph_eq (Bs : AdeleComponentProperties k) (m : ℕ) : {x : v.adicCompletion k | Valued.v x = WithZero.exp (-(m : ℤ))} = {x | ‖x‖ ≤ q v ^ (-(m : ℤ))} \ {x | ‖x‖ ≤ q v ^ (-((m + 1 : ℕ) : ℤ))} := by
  have hq := q_gt v
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_diff, not_le]
  constructor
  · intro h
    rw [((Bs.nrm v x).2.1 m).1 h]
    exact ⟨le_rfl, zpow_lt_zpow_right₀ hq (by push_cast; omega)⟩
  · rintro ⟨h1, h2⟩
    have x0 : x ≠ 0 := fun e => by
      rw [e, norm_zero] at h2
      exact absurd h2 (not_lt.2 (zpow_nonneg (by linarith) _))
    have hv : Valued.v x = WithZero.exp (-(-WithZero.log (Valued.v x))) := by rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 x0)]
    have nx := ((Bs.nrm v x).2.1 _).1 hv
    rw [nx] at h1 h2
    have a1 := (zpow_le_zpow_iff_right₀ hq).1 h1
    have a2 := (zpow_lt_zpow_iff_right₀ hq).1 h2
    rw [hv]
    congr 2
    push_cast at a2
    omega

theorem vol_sph (Bs : AdeleComponentProperties k) (lcF : GodementJacquet.AdicCompletionProperMeasure) (μ : Measure (v.adicCompletion k)) [hμ : μ.IsAddHaarMeasure] {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (m : ℕ) :
    (μ {x : v.adicCompletion k | Valued.v x = WithZero.exp (-(m : ℤ))}).toReal = (q v)⁻¹ ^ m * (1 - (q v)⁻¹) * (μ {x | ‖x‖ ≤ 1}).toReal := by
  have hq := q_gt v
  have q0 : (0 : ℝ) < q v := by linarith
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  have fO : μ {x : v.adicCompletion k | ‖x‖ ≤ 1} ≠ ⊤ := by
    have : {x : v.adicCompletion k | ‖x‖ ≤ 1} = Metric.closedBall 0 1 := by ext x; simp
    rw [this]; exact (isCompact_closedBall _ _).measure_lt_top.ne
  have sub : {x : v.adicCompletion k | ‖x‖ ≤ q v ^ (-((m + 1 : ℕ) : ℤ))} ⊆ {x | ‖x‖ ≤ q v ^ (-(m : ℤ))} := fun x hx =>
    le_trans hx (zpow_le_zpow_right₀ hq.le (by push_cast; omega))
  have f1 : μ {x : v.adicCompletion k | ‖x‖ ≤ q v ^ (-((m + 1 : ℕ) : ℤ))} ≠ ⊤ := by
    rw [vol_ball Bs lcF μ hϖ]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top fO
  rw [sph_eq Bs, measure_diff sub (measurableSet_norm_le₂ _).nullMeasurableSet f1, ENNReal.toReal_sub_of_le (measure_mono sub) (by rw [vol_ball Bs lcF μ hϖ]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top fO),
    vol_ball Bs lcF μ hϖ, vol_ball Bs lcF μ hϖ, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (zpow_nonneg q0.le _), ENNReal.toReal_ofReal (zpow_nonneg q0.le _)]
  rw [_root_.zpow_neg, _root_.zpow_neg, zpow_natCast, zpow_natCast, pow_succ, inv_pow]
  field_simp

end GeneralLinearForms.Proofs₂.ZetaIntegralSphereVolume

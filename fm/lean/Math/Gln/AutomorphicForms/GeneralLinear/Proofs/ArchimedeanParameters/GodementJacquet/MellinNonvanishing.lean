import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.PlaceByPlace

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.Proofs₂.HaarGroupIntegrability GeneralLinearForms.Proofs₂.LocalZetaEquation

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def be (x : 𝕜) : ℝ := max 0 (1 - 2 * ‖x - 1‖)
theorem continuous_be₃ : Continuous (be : 𝕜 → ℝ) := by unfold be; fun_prop
theorem be_nonneg (x : 𝕜) : 0 ≤ be x := le_max_left _ _
theorem be_le_one (x : 𝕜) : be x ≤ 1 := max_le zero_le_one (by linarith [norm_nonneg (x - 1)])
theorem be_eq_zero_of_half_le (x : 𝕜) (h : 1 / 2 ≤ ‖x - 1‖) : be x = 0 := max_eq_left (by linarith)
theorem hasCompactSupport_be : HasCompactSupport (be : 𝕜 → ℝ) :=
  HasCompactSupport.intro (isCompact_closedBall (1 : 𝕜) (1 / 2)) fun x hx => be_eq_zero_of_half_le x (by
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx; exact hx.le)

theorem KD_ofReal_be : IsRapidDecayAtZeroAndInfinity (fun t : 𝕜ˣ => ((be t.val : ℝ) : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.comp (continuous_be₃.comp Units.continuous_val), fun σ => ⟨Real.exp (|σ| * (dd 𝕜 * Real.log 2)), fun t => ?_⟩⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (be_nonneg _)]
  have ht0 : 0 < ‖t.val‖ := norm_pos_iff.2 t.ne_zero
  have hmd : 0 < md t.val := pow_pos ht0 _
  by_cases h : 1 / 2 ≤ ‖t.val - 1‖
  · rw [be_eq_zero_of_half_le _ h]; positivity
  · rw [not_le] at h
    have h1 : ‖t.val‖ ≤ 2 := by
      have := norm_add_le (t.val - 1) 1
      rw [sub_add_cancel, norm_one] at this; linarith
    have h2 : 1 / 2 ≤ ‖t.val‖ := by
      have := norm_sub_norm_le (1 : 𝕜) (1 - t.val)
      rw [sub_sub_cancel, norm_one, norm_sub_rev] at this; linarith
    have l1 : Real.log ‖t.val‖ ≤ Real.log 2 := Real.log_le_log ht0 h1
    have l2 : -Real.log 2 ≤ Real.log ‖t.val‖ := by
      rw [← Real.log_inv]; exact Real.log_le_log (by norm_num) (by linarith)
    have l3 : |σ * Real.log ‖t.val‖| ≤ |σ| * Real.log 2 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨l2, l1⟩) (abs_nonneg _)
    rw [Real.rpow_def_of_pos hmd, ← Real.exp_add]
    refine (be_le_one _).trans (Real.one_le_exp ?_)
    unfold md
    rw [Real.log_pow]
    have l4 := (abs_le.1 l3).1
    have hd : (0 : ℝ) ≤ dd 𝕜 := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left l4 hd]

theorem character_zero_one_eq_modulus (t : 𝕜ˣ) : ch (0, 1) t = ((md t.val : ℝ) : ℂ) := by
  have hmd : 0 < md t.val := pow_pos (norm_pos_iff.2 t.ne_zero) _
  unfold ch
  simp only [zpow_zero, one_mul]
  rw [← Complex.ofReal_exp, Real.exp_log hmd]

theorem k0_ex (hch : ModulusCharacterKernelRules) [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (x : CharacterEntry) :
    ∃ k₀ : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k₀ ∧ UnitsMellinTransform μ k₀ x ≠ 0 := by
  obtain ⟨-, -, -, hchx, -, -, -, hKD⟩ := hch 𝕜
  have k1 := (hKD _ KD_ofReal_be).1 (0, 1)
  have k2 := (hKD _ k1).1 x
  refine ⟨_, k2, ?_⟩
  have e : UnitsMellinTransform μ (fun t : 𝕜ˣ => ((be t.val : ℝ) : ℂ) * ch (0, 1) t * ch x t) x = ((∫ t : 𝕜, be t ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    unfold UnitsMellinTransform UnitsIntegral
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t = 0
    · subst ht
      simp only [dif_pos, zero_div]
      rw [be_eq_zero_of_half_le (0 : 𝕜) (by simp; norm_num)]; simp
    · have hmd : 0 < md t := pow_pos (norm_pos_iff.2 ht) _
      have hc : ch x (Units.mk0 t ht) ≠ 0 := ((hchx x).2.2 (Units.mk0 t ht) 1).2.1
      simp only [dif_neg ht, character_zero_one_eq_modulus, Units.val_mk0]
      have hm' : ((md t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hmd.ne'
      field_simp
  rw [e]
  have : 0 < ∫ t : 𝕜, be t ∂μ :=
    continuous_be₃.integral_pos_of_hasCompactSupport_nonneg_nonzero hasCompactSupport_be be_nonneg (x := 1) (by simp [be])
  exact_mod_cast this.ne'

end GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation

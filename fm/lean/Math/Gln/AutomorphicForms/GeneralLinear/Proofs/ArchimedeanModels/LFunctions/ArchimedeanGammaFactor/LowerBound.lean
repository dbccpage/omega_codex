import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGammaFactor.UpperBound

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorGrowth
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.HaarGroupIntegrability

theorem two_pow {m e E : ℝ} (h1 : 1 / 2 ≤ m) (h2 : m ≤ 2) (he : |e| ≤ E) : (2 : ℝ) ^ (-E) ≤ m ^ e ∧ m ^ e ≤ (2 : ℝ) ^ E := by
  have hm : 0 < m := by linarith
  have hl : |Real.log m| ≤ Real.log 2 := by
    rw [abs_le]; constructor
    · have := Real.log_le_log (by norm_num) h1
      rw [one_div, Real.log_inv] at this; exact this
    · exact Real.log_le_log hm h2
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h3 : |Real.log m * e| ≤ Real.log 2 * E := by
    rw [abs_mul]; exact mul_le_mul hl he (abs_nonneg _) hl2
  rw [Real.rpow_def_of_pos hm, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos two_pos]
  rw [abs_le] at h3
  exact ⟨Real.exp_le_exp.2 (by linarith [h3.1]), Real.exp_le_exp.2 h3.2⟩

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

theorem lower (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (V : GL (Fin n) 𝕜 → ℂ) (hV : Continuous V) (β₀ : Mx n 𝕜 → ℝ) (hc : Continuous β₀)
    (hs : HasCompactSupport β₀) (h0 : ∀ x, 0 ≤ β₀ x) (hpos : 0 < ∫ x, β₀ x ∂muM μ n n)
    (hS : ∀ y : GL (Fin n) 𝕜, β₀ y.val ≠ 0 → 1 / 2 ≤ (V y / V 1).re ∧ ‖V y‖ ≤ 2 * ‖V 1‖ ∧ 1 / 2 ≤ md (dt y).val ∧ md (dt y).val ≤ 2)
    (hU : ∀ x, β₀ x ≠ 0 → IsUnit (of x)) (hV1 : V 1 ≠ 0) (E : ℝ) : ∃ δ > 0, ∀ e : ℝ, |e| ≤ E →
      δ ≤ ‖GeneralLinearIntegral μ (fun y => (β₀ y.val : ℂ) * V y * ((md (dt y).val ^ e : ℝ) : ℂ))‖ := by
  have := haar (n := n) μ
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hβi : Integrable β₀ (muM μ n n) := hc.integrable_of_hasCompactSupport hs
  have hn1 : 0 < ‖V 1‖ := norm_pos_iff.2 hV1
  set κ : ℝ := 1 / 2 * ((2 : ℝ) ^ (-E) / 2 ^ n) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨‖V 1‖ * (κ * ∫ x, β₀ x ∂muM μ n n), by positivity, fun e he => ?_⟩
  unfold GeneralLinearIntegral
  set G : GL (Fin n) 𝕜 → ℂ := fun y => (β₀ y.val : ℂ) * V y * ((md (dt y).val ^ e : ℝ) : ℂ) with hG
  set f : Mx n 𝕜 → ℂ := fun x => ex0 G x / md (of x).det ^ n with hf
  have hfm : AEStronglyMeasurable f (muM μ n n) := by
    have c0 : Continuous (fun x : GL (Fin n) 𝕜 => (x.val : Matrix (Fin n) (Fin n) 𝕜)) := Units.continuous_val
    have c0' : Continuous (fun x : GL (Fin n) 𝕜 => (β₀ x.val : ℂ)) :=
      continuous_ofReal.comp (Continuous.comp (g := fun y : Mx n 𝕜 => β₀ y) hc c0)
    have c1 : Continuous G := (c0'.mul hV).mul (cmr e)
    have c2 : Continuous (fun x : Mx n 𝕜 => ((md (of x).det : ℝ) : ℂ) ^ n) := by
      unfold md
      exact (continuous_ofReal.comp ((continuous_norm.comp (continuous_id.matrix_det :
        Continuous fun y : Matrix (Fin n) (Fin n) 𝕜 => y.det)).pow _)).pow n
    exact ((measurable_extendByZero₂ _ c1).div c2.measurable).aestronglyMeasurable
  have hpt : ∀ x : Mx n 𝕜, ‖f x‖ ≤ (2 * ‖V 1‖ * (2 : ℝ) ^ E * 2 ^ n) * β₀ x ∧ κ * β₀ x ≤ (f x / V 1).re := by
    intro x
    by_cases hb : β₀ x ≠ 0
    · have h := hU x hb
      have e3 : β₀ h.unit.val = β₀ x := rfl
      have e1 : (dt h.unit).val = (of x).det := rfl
      obtain ⟨s1, s2, s3, s4⟩ := hS h.unit (by rw [e3]; exact hb)
      rw [e1] at s3 s4
      have hfx : f x = (β₀ x : ℂ) * V h.unit * ((md (of x).det ^ e : ℝ) : ℂ) / md (of x).det ^ n := by
        simp only [hf, hG, ex0, dif_pos h]; rw [e3, e1]
      set m := md (of x).det
      have hm : 0 < m := by linarith
      obtain ⟨t1, t2⟩ := two_pow s3 s4 he
      have hme : 0 < m ^ e := Real.rpow_pos_of_pos hm e
      have p1 : (m ^ n)⁻¹ ≤ 2 ^ n := by
        have : (1 / 2 : ℝ) ^ n ≤ m ^ n := pow_le_pow_left₀ (by norm_num) s3 n
        calc (m ^ n)⁻¹ ≤ ((1 / 2 : ℝ) ^ n)⁻¹ := inv_anti₀ (by positivity) this
          _ = 2 ^ n := by rw [one_div, inv_pow, inv_inv]
      have p2 : ((2 : ℝ) ^ n)⁻¹ ≤ (m ^ n)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hm.le s4 n)
      constructor
      · rw [hfx, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (h0 x), Real.norm_of_nonneg hme.le, Real.norm_of_nonneg hm.le, div_eq_mul_inv]
        calc β₀ x * ‖V h.unit‖ * m ^ e * (m ^ n)⁻¹ ≤ β₀ x * (2 * ‖V 1‖) * (2 : ℝ) ^ E * 2 ^ n := by
              have := h0 x
              gcongr
          _ = _ := by ring
      · have e5 : f x / V 1 = ((β₀ x * (m ^ e * (m ^ n)⁻¹) : ℝ) : ℂ) * (V h.unit / V 1) := by
          rw [hfx]; push_cast; ring
        rw [e5, Complex.re_ofReal_mul]
        have q1 : (2 : ℝ) ^ (-E) / 2 ^ n ≤ m ^ e * (m ^ n)⁻¹ := by
          rw [div_eq_mul_inv]; exact mul_le_mul t1 p2 (by positivity) hme.le
        have q0 : 0 ≤ (2 : ℝ) ^ (-E) / 2 ^ n := by positivity
        calc κ * β₀ x = β₀ x * ((2 : ℝ) ^ (-E) / 2 ^ n) * (1 / 2) := by rw [hκ]; ring
          _ ≤ β₀ x * (m ^ e * (m ^ n)⁻¹) * (V h.unit / V 1).re := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left q1 (h0 x)) s1 (by norm_num)
            exact mul_nonneg (h0 x) (by positivity)
    · have hb : β₀ x = 0 := not_not.1 hb
      have hz : f x = 0 := by
        by_cases h : IsUnit (of x)
        · have e3 : β₀ h.unit.val = β₀ x := rfl
          simp only [hf, hG, ex0, dif_pos h]; rw [e3, hb]; simp
        · simp only [hf, ex0, dif_neg h]; simp
      rw [hz, hb]; simp
  have hfi : Integrable f (muM μ n n) := (hβi.const_mul _).mono' hfm (ae_of_all _ fun x => (hpt x).1)
  have hre : (∫ x, f x / V 1 ∂muM μ n n).re = ∫ x, (f x / V 1).re ∂muM μ n n :=
    (Complex.reCLM.integral_comp_comm (hfi.div_const _)).symm
  have h1 : κ * ∫ x, β₀ x ∂muM μ n n ≤ (∫ x, f x / V 1 ∂muM μ n n).re := by
    rw [hre, ← integral_const_mul]
    exact integral_mono (hβi.const_mul κ) (hfi.div_const _).re (fun x => (hpt x).2)
  rw [integral_div] at h1
  have h2 := h1.trans (Complex.re_le_norm _)
  rw [norm_div, le_div_iff₀ hn1] at h2
  linarith

end GeneralLinearForms.Proofs₂.GammaFactorGrowth

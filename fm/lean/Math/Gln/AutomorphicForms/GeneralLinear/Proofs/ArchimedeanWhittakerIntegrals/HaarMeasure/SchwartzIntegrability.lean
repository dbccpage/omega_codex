import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.InverseNormBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.Fubini

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.HaarGroupIntegrability
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

theorem measurable_extendByZero₂ (F : GL (Fin n) 𝕜 → ℂ) (hF : Continuous F) : Measurable (ex0 F) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have := GeneralLinearForms.Proofs₂.L_j35.measurable_extendByZero_prod (X := Unit) (fun p : Unit × GL (Fin n) 𝕜 => F p.2) (hF.comp continuous_snd)
  exact this.comp (measurable_const.prodMk measurable_id : Measurable fun x : Mx n 𝕜 => ((), x))

theorem pw (t : ℝ) (ht : 0 ≤ t) (M : ℕ) : (1 + t) ^ M ≤ 2 ^ M * (1 + t ^ M) := by
  rcases le_total t 1 with h | h
  · calc (1 + t) ^ M ≤ 2 ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
      _ ≤ 2 ^ M * (1 + t ^ M) := le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ht M])
  · calc (1 + t) ^ M ≤ (2 * t) ^ M := pow_le_pow_left₀ (by positivity) (by linarith) M
      _ = 2 ^ M * t ^ M := mul_pow _ _ _
      _ ≤ 2 ^ M * (1 + t ^ M) := by gcongr; linarith

theorem haar (μ : Measure 𝕜) [μ.IsAddHaarMeasure] : (muM μ n n).IsAddHaarMeasure := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  unfold muM
  have : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
  have : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  infer_instance

theorem hint (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (Ψ : 𝓢(Mx n 𝕜, ℂ)) (M : ℕ) :
    Integrable (fun x : Mx n 𝕜 => P x ^ M * ‖Ψ x‖) (muM μ n n) := by
  have := haar (n := n) μ
  have h0 := Ψ.integrable_pow_mul (muM μ n n) 0
  have h1 := Ψ.integrable_pow_mul (muM μ n n) M
  refine Integrable.mono' ((h0.add h1).const_mul (2 ^ M)) ?_ (ae_of_all _ fun x => ?_)
  · have : Continuous (fun x : Mx n 𝕜 => P x ^ M * ‖Ψ x‖) := by
      unfold P; exact ((continuous_const.add continuous_norm).pow M).mul Ψ.continuous.norm
    exact this.aestronglyMeasurable
  · have hp := P_one x
    rw [Real.norm_of_nonneg (by positivity)]
    have := pw ‖x‖ (norm_nonneg x) M
    simp only [Pi.add_apply, pow_zero, one_mul]
    calc P x ^ M * ‖Ψ x‖ ≤ 2 ^ M * (1 + ‖x‖ ^ M) * ‖Ψ x‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := by ring

theorem core (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (Ψ : 𝓢(Mx n 𝕜, ℂ)) (W κ : GL (Fin n) 𝕜 → ℂ) (hW : Continuous W)
    (hκ : Continuous κ) (B C : ℝ) (N q : ℕ)
    (hb : ∀ x, ‖W x‖ ≤ B * (P (fun a b => x.val a b : Mx n 𝕜) ^ N * (1 + (md (dt x).val)⁻¹)) ^ q)
    (hc : ∀ x, ‖κ x‖ ≤ C * md (dt x).val ^ (n + q)) :
    IGc μ (fun x => Ψ x.val * W x * κ x) := by
  unfold IGc
  have hK : (1 : ℝ) ≤ (n ! : ℝ) ^ dd 𝕜 := one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt n.factorial_pos)
  refine Integrable.mono' ((hint μ Ψ ((N + n * dd 𝕜) * q)).const_mul (|B| * |C| * (2 * (n ! : ℝ) ^ dd 𝕜) ^ q)) ?_
    (ae_of_all _ fun x => ?_)
  · have c1 : Continuous (fun x : GL (Fin n) 𝕜 => Ψ x.val * W x * κ x) :=
      by
      have c0 : Continuous (fun x : GL (Fin n) 𝕜 => (x.val : Matrix (Fin n) (Fin n) 𝕜)) := Units.continuous_val
      have c0' : Continuous (fun x : GL (Fin n) 𝕜 => Ψ x.val) := Continuous.comp (g := fun y : Mx n 𝕜 => Ψ y) Ψ.continuous c0
      exact (c0'.mul hW).mul hκ
    have c2 : Continuous (fun x : Mx n 𝕜 => ((md (of x).det : ℝ) : ℂ) ^ n) := by
      unfold md
      exact (continuous_ofReal.comp ((continuous_norm.comp (continuous_id.matrix_det :
        Continuous fun y : Matrix (Fin n) (Fin n) 𝕜 => y.det)).pow _)).pow n
    exact ((measurable_extendByZero₂ _ c1).div c2.measurable).aestronglyMeasurable
  · have hp := P_one x
    by_cases h : IsUnit (of x)
    · have hdet : (of x).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 h).ne_zero
      have hm : 0 < md (of x).det := by unfold md; exact pow_pos (norm_pos_iff.2 hdet) _
      have hb' := hb h.unit
      have hc' := hc h.unit
      have e1 : (dt h.unit).val = (of x).det := rfl
      have e2 : (fun a b => h.unit.val a b : Mx n 𝕜) = x := rfl
      rw [e1] at hb' hc'
      rw [e2] at hb'
      have key := pow_mul_one_add_inv_pow_mul_div_le hm hp hK (n * dd 𝕜) N q n (md_det_le_factorial_pow_mul_P_pow x)
      set m := md (of x).det
      set T := (P x ^ N * (1 + m⁻¹)) ^ q
      have hT : 0 ≤ T := by positivity
      have hW' : ‖W h.unit‖ ≤ |B| * T := hb'.trans (mul_le_mul_of_nonneg_right (le_abs_self B) hT)
      have hκ' : ‖κ h.unit‖ ≤ |C| * m ^ (n + q) := hc'.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
      unfold ex0
      rw [dif_pos h, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hm.le]
      have e3 : Ψ h.unit.val = Ψ x := rfl
      rw [e3]
      calc ‖Ψ x‖ * ‖W h.unit‖ * ‖κ h.unit‖ / m ^ n ≤ ‖Ψ x‖ * (|B| * T) * (|C| * m ^ (n + q)) / m ^ n := by gcongr
        _ = |B| * |C| * ‖Ψ x‖ * (T * m ^ (n + q) / m ^ n) := by ring
        _ ≤ |B| * |C| * ‖Ψ x‖ * ((2 * (n ! : ℝ) ^ dd 𝕜) ^ q * P x ^ ((N + n * dd 𝕜) * q)) := by gcongr
        _ = _ := by ring
    · unfold ex0
      rw [dif_neg h]
      simp only [zero_div, norm_zero]
      positivity

end GeneralLinearForms.Proofs₂.HaarGroupIntegrability

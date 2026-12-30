import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.MellinRatio
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.MellinTransforms
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.GroupIntegrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Iwasawa.DeterminantNormBound

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorGrowth
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.HaarGroupIntegrability

theorem ineq {P m K τ : ℝ} {A r E : ℕ} (hP : 1 ≤ P) (hm : 0 < m) (hK : 1 ≤ K) (h : m ≤ K * P ^ A) (h1 : (r : ℝ) ≤ τ) (h2 : τ ≤ r + E) :
    (P * (1 + m⁻¹)) ^ r * m ^ τ ≤ (2 * K) ^ r * K ^ E * P ^ (r + A * r + A * E) := by
  have hP0 : 0 < P := by linarith
  have hb : 1 ≤ K * P ^ A := by
    have := one_le_pow₀ hP (n := A); nlinarith
  have e1 : m ^ τ = m ^ r * m ^ (τ - r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hm]; congr 1; ring
  have e2 : (P * (1 + m⁻¹)) ^ r * m ^ r = (P * (m + 1)) ^ r := by
    rw [← mul_pow]; congr 1; field_simp
  have e3 : m ^ (τ - r) ≤ (K * P ^ A) ^ E := by
    calc m ^ (τ - r) ≤ (K * P ^ A) ^ (τ - r) := Real.rpow_le_rpow hm.le h (by linarith)
      _ ≤ (K * P ^ A) ^ (E : ℝ) := Real.rpow_le_rpow_of_exponent_le hb (by linarith)
      _ = _ := Real.rpow_natCast _ _
  have e4 : (P * (m + 1)) ^ r ≤ (P * (2 * (K * P ^ A))) ^ r := by
    apply pow_le_pow_left₀ (by positivity)
    apply mul_le_mul_of_nonneg_left _ hP0.le
    linarith
  calc (P * (1 + m⁻¹)) ^ r * m ^ τ = (P * (m + 1)) ^ r * m ^ (τ - r) := by rw [e1, ← mul_assoc, e2]
    _ ≤ (P * (2 * (K * P ^ A))) ^ r * (K * P ^ A) ^ E := by
      apply mul_le_mul e4 e3 (Real.rpow_nonneg hm.le _) (by positivity)
    _ = _ := by ring

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

theorem upper (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (W : GL (Fin n) 𝕜 → ℂ) (B : ℝ) (r E : ℕ)
    (hW : ∀ x, ‖W x‖ ≤ B * ((1 + ‖(fun a b => x.val a b : Mx n 𝕜)‖) * (1 + (md (dt x).val)⁻¹)) ^ r) :
    ∃ (N : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ (Ψ : Mx n 𝕜 → ℂ) (D τ : ℝ) (F : GL (Fin n) 𝕜 → ℂ), (∀ x, ‖Ψ x‖ * (1 + ‖x‖) ^ N ≤ D) → (r : ℝ) ≤ τ → τ ≤ r + E →
      (∀ y, ‖F y‖ / md (dt y).val ^ n ≤ ‖Ψ y.val‖ * ‖W y‖ * md (dt y).val ^ τ) → ‖GeneralLinearIntegral μ F‖ ≤ D * K := by
  have := haar (n := n) μ
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  set L : ℕ := Module.finrank ℝ (Mx n 𝕜) + 1 with hL
  set Q : ℕ := r + n * dd 𝕜 * r + n * dd 𝕜 * E with hQ
  set K0 : ℝ := (n ! : ℝ) ^ dd 𝕜 with hK0
  have hK : (1 : ℝ) ≤ K0 := one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt n.factorial_pos)
  have hint : Integrable (fun x : Mx n 𝕜 => (1 + ‖x‖) ^ (-(L : ℝ))) (muM μ n n) :=
    integrable_one_add_norm (by rw [hL]; push_cast; linarith)
  set K1 : ℝ := |B| * ((2 * K0) ^ r * K0 ^ E) with hK1
  have hK1n : 0 ≤ K1 := by positivity
  refine ⟨Q + L, K1 * ∫ x : Mx n 𝕜, (1 + ‖x‖) ^ (-(L : ℝ)) ∂muM μ n n,
    mul_nonneg hK1n (integral_nonneg fun x => Real.rpow_nonneg (by positivity) _), fun Ψ D τ F hΨ h1 h2 hF => ?_⟩
  unfold GeneralLinearIntegral
  have hD : 0 ≤ D := le_trans (by positivity) (hΨ 0)
  have hb := norm_integral_le_of_norm_le (f := fun x : Mx n 𝕜 => ex0 F x / md (of x).det ^ n) (hint.const_mul (D * K1)) (ae_of_all _ fun x => ?_)
  · rw [integral_const_mul] at hb
    linarith
  · have hp := P_one x
    have hp0 : 0 < P x := by linarith
    have eP : (1 + ‖x‖) = P x := rfl
    rw [eP, Real.rpow_neg hp0.le, Real.rpow_natCast]
    by_cases h : IsUnit (of x)
    · have hdet : (of x).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 h).ne_zero
      have hm : 0 < md (of x).det := by unfold md; exact pow_pos (norm_pos_iff.2 hdet) _
      have hb' := hW h.unit
      have hF' := hF h.unit
      have e1 : (dt h.unit).val = (of x).det := rfl
      have e2 : (fun a b => h.unit.val a b : Mx n 𝕜) = x := rfl
      have e3 : Ψ h.unit.val = Ψ x := rfl
      rw [e1] at hb' hF'
      rw [e2, eP] at hb'
      rw [e3] at hF'
      have key := ineq hp hm hK (md_det_le_factorial_pow_mul_P_pow x) h1 h2
      set m := md (of x).det
      have hW' : ‖W h.unit‖ ≤ |B| * (P x * (1 + m⁻¹)) ^ r := hb'.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
      have hΨ' := hΨ x
      rw [eP, pow_add] at hΨ'
      have hΨ2 : ‖Ψ x‖ * P x ^ Q ≤ D * (P x ^ L)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
      have hmt : 0 ≤ m ^ τ := Real.rpow_nonneg hm.le _
      unfold ex0
      rw [dif_pos h, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hm.le]
      calc ‖F h.unit‖ / m ^ n ≤ ‖Ψ x‖ * ‖W h.unit‖ * m ^ τ := hF'
        _ ≤ ‖Ψ x‖ * (|B| * (P x * (1 + m⁻¹)) ^ r) * m ^ τ := by gcongr
        _ = ‖Ψ x‖ * |B| * ((P x * (1 + m⁻¹)) ^ r * m ^ τ) := by ring
        _ ≤ ‖Ψ x‖ * |B| * ((2 * K0) ^ r * K0 ^ E * P x ^ Q) := by gcongr
        _ = K1 * (‖Ψ x‖ * P x ^ Q) := by rw [hK1]; ring
        _ ≤ K1 * (D * (P x ^ L)⁻¹) := by gcongr
        _ = _ := by ring
    · unfold ex0
      rw [dif_neg h]
      simp only [zero_div, norm_zero]
      positivity

end GeneralLinearForms.Proofs₂.GammaFactorGrowth

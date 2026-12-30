import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.TateIntegrals.MeanZeroConvolution

open Filter Complex MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateConditionalConvergence
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant

variable {𝕜 : Type} [RCLike 𝕜]

theorem main : ArchimedeanWhittakerIntegrals.St_f1 → ArchimedeanWhittakerIntegrals.St_z1 → ArchimedeanWhittakerIntegrals.St_t1 → OneVariableTateIntegralFormula := by
  intro f1 z1 t1 𝕜 _ _ _ μ c i hSD hc
  have := hSD.1
  have hmc : ((md c : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (modulus_unit_pos hc).ne'
  refine ⟨-(Units.mk0 c hc), ((md c : ℝ) : ℂ)⁻¹, inv_ne_zero hmc, fun z β hz0 hz1 hβ => ?_⟩
  set B := DirectionalDerivative₂ β (star c) with hBd
  have hBp : IsSmoothCompactlySupported B := Bp_Dv_of_Bp hβ _
  change Integrable (fun τ => Z1 μ (fun t => B (t + τ)) (i, z)) μ ∧
    iL 𝕜 (i, z) * ∫ τ, Z1 μ (fun t => B (t + τ)) (i, z) * ek (-(c * τ)) ∂μ =
      ((md c : ℝ) : ℂ)⁻¹ * ch (-i, 1 - z) (-(Units.mk0 c hc)) * iR 𝕜 (i, z) * ∫ τ, B τ * ek (-(c * τ)) ∂μ
  have hd1 : (1 : ℝ) / dd 𝕜 ≤ 1 := by
    rw [div_le_one (by exact_mod_cast dpos (𝕜 := 𝕜))]; exact_mod_cast dpos (𝕜 := 𝕜)
  have hz2 : z.re < 1 := hz1.trans_le hd1
  obtain ⟨hint, hG⟩ := G_int μ (i, z) hz0 hz1 B hBp (integral_Dv_eq_zero hβ _ μ)
  simp_rw [zetaIntegral_eq_integral_additiveKernel]
  refine ⟨hG, ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_schwartzMap_eq_of_bump hBp
  obtain ⟨Φ', hΦ', -⟩ := f1 𝕜 μ hSD Φ
  rw [hΦ] at hΦ'
  have hΦ'' : (Φ' : 𝕜 → ℂ) = F1 μ B := funext hΦ'
  set h : 𝕜 → ℂ := fun y => F1 μ B y * Kf (-i, 1 - z) y with hh
  have hi : Integrable h μ := by
    have := (integrable_units_iff_integrable_additiveKernel μ Φ' (-i, 1 - z)).1 ((z1 𝕜 μ hSD.1 Φ').1 (-i, 1 - z) (by simpa using hz2))
    rwa [hΦ''] at this
  have key : ∀ τ, (∫ t, B (t + τ) * Kf (i, z) t ∂μ) * iL 𝕜 (i, z) = F1 μ h (-τ) * iR 𝕜 (i, z) := by
    intro τ
    obtain ⟨Φτ, hτ⟩ := exists_schwartzMap_eq_of_bump (bump_translate hBp τ)
    have := t1 𝕜 μ hSD Φτ (i, z) hz0 hz2
    rw [hτ, zetaIntegral_eq_integral_additiveKernel, zetaIntegral_eq_integral_additiveKernel] at this
    rw [this]
    congr 1
    unfold F1
    congr 1; funext y
    have e := F1_tr μ B τ y
    unfold F1 at e
    rw [e, hh, show y * -τ = -(τ * y) by ring]
    unfold F1
    ring
  have e1 : iL 𝕜 (i, z) * ∫ τ, (∫ t, B (t + τ) * Kf (i, z) t ∂μ) * ek (-(c * τ)) ∂μ = iR 𝕜 (i, z) * F1 μ (F1 μ h) c := by
    rw [← integral_const_mul]
    conv_rhs => unfold F1
    rw [← integral_neg_eq_self, ← integral_const_mul]
    congr 1; funext τ
    have k := key (-τ)
    rw [neg_neg] at k
    unfold F1 at k
    rw [show -(c * -τ) = τ * c by ring]
    linear_combination ek (τ * c) * k
  rw [e1]
  by_cases hR : iR 𝕜 (i, z) = 0
  · simp [hR]
  have hF : Integrable (F1 μ h) μ := by
    have := (hG.comp_neg).mul_const (iL 𝕜 (i, z) / iR 𝕜 (i, z))
    refine this.congr (Eventually.of_forall fun τ => ?_)
    have k := key (-τ)
    rw [neg_neg] at k
    show (∫ t, B (t + -τ) * Kf (i, z) t ∂μ) * (iL 𝕜 (i, z) / iR 𝕜 (i, z)) = F1 μ h τ
    rw [← mul_div_assoc, k, mul_div_assoc, div_self hR, mul_one]
  have hcont : ContinuousAt h (-c) := by
    have c1 : ContinuousAt (F1 μ B) (-c) := by rw [← hΦ'']; exact Φ'.continuous.continuousAt
    exact c1.mul (Kf_diff _ (neg_ne_zero.2 hc)).continuousAt
  rw [inversion μ hSD h c hi hF hcont, hh]
  have e2 := additiveKernel_eq_character_div_modulus (-i, 1 - z) (-(Units.mk0 c hc))
  rw [Units.val_neg, Units.val_mk0] at e2
  have e3 : md (-c) = md c := by simp [md]
  have e4 : F1 μ B (-c) = ∫ τ, B τ * ek (-(c * τ)) ∂μ := by
    unfold F1; congr 1; funext τ; rw [show τ * -c = -(c * τ) by ring]
  simp only [e2, e3, e4]
  ring

end GeneralLinearForms.Proofs₂.TateConditionalConvergence

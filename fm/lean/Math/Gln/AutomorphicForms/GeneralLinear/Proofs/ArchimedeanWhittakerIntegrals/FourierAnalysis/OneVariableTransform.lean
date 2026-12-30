import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.FourierAnalysis.RealInnerProduct

open Complex MeasureTheory SchwartzMap FourierTransform
open scoped ComplexConjugate RealInnerProductSpace

noncomputable section
namespace GeneralLinearForms.Proofs₂.OneVariableFourierTransform
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

attribute [local instance] innerProductStructure

lemma csq {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (c : NNReal)
    (h : ∫ x : 𝕜, Real.exp (-Real.pi * dd 𝕜 * ‖x‖ ^ 2) ∂(c • (volume : Measure 𝕜)) = 1) :
    (c : ℂ) * ((dd 𝕜 : ℂ) ^ dd 𝕜)⁻¹ * c = 1 := by
  have hd : 0 < (dd 𝕜 : ℝ) := dpos
  rw [integral_smul_nnreal_measure] at h
  have h1 : ∀ x : 𝕜, Real.exp (-Real.pi * dd 𝕜 * ‖x‖ ^ 2) = Real.exp (-(Real.pi * dd 𝕜) * ‖x‖ ^ 2) := by
    intro x; congr 1; ring
  simp_rw [h1] at h
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (mul_pos Real.pi_pos hd), NNReal.smul_def, smul_eq_mul] at h
  have h2 : Real.pi / (Real.pi * dd 𝕜) = (dd 𝕜 : ℝ)⁻¹ := by
    field_simp
  rw [h2] at h
  have h3 : (((dd 𝕜 : ℝ)⁻¹) ^ ((Module.finrank ℝ 𝕜 : ℝ) / 2)) ^ 2 = ((dd 𝕜 : ℝ) ^ dd 𝕜)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 hd.le)]
    have : (Module.finrank ℝ 𝕜 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((dd 𝕜 : ℕ) : ℝ) := by
      unfold dd; push_cast; ring
    rw [this, Real.rpow_natCast, inv_pow]
  have h4 : (c : ℝ) * ((dd 𝕜 : ℝ) ^ dd 𝕜)⁻¹ * c = 1 := by
    rw [← h3]
    calc _ = ((c : ℝ) * ((dd 𝕜 : ℝ)⁻¹) ^ ((Module.finrank ℝ 𝕜 : ℝ) / 2)) ^ 2 := by ring
      _ = 1 := by rw [h]; norm_num
  have h5 := congrArg (fun r : ℝ => (r : ℂ)) h4
  simpa using h5

theorem main : St_rc → St_f1 := by
  intro _ 𝕜 _ _ _ μ hSD Φ
  obtain ⟨hμ, hG⟩ := hSD
  have hc : μ = μ.addHaarScalarFactor volume • (volume : Measure 𝕜) :=
    Measure.isAddLeftInvariant_eq_smul μ volume
  set c := μ.addHaarScalarFactor (volume : Measure 𝕜) with hcd
  rw [hc] at hG ⊢
  have hcc := csq c hG
  let Ψ : 𝓢(𝕜, ℂ) := (c : ℂ) • 𝓕 Φ
  refine ⟨compCLMOfContinuousLinearEquiv ℂ A Ψ, fun y => ?_, fun x => ?_⟩
  · rw [f1_eq]
    rfl
  · rw [f1_eq]
    have e1 : ((compCLMOfContinuousLinearEquiv ℂ A Ψ : 𝓢(𝕜, ℂ)) : 𝕜 → ℂ) = fun v => Ψ (A v) := rfl
    rw [e1, four_comp (fun u => Ψ u) x]
    have e2 : 𝓕 (fun u => Ψ u) x = c * Φ (-x) := by
      have e3 : 𝓕 (fun u => Ψ u) x = (𝓕 Ψ) x := rfl
      have e4 : 𝓕 Ψ = (c : ℂ) • 𝓕 (𝓕 Φ) := fourier_smul _ _
      have e5 : (𝓕 (𝓕 Φ)) x = Φ (-x) := by
        have e6 : (𝓕⁻ (𝓕 Φ)) (-x) = Φ (-x) := by rw [fourierInv_fourier_eq]
        rw [← e6, fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg]
        rfl
      rw [e3, e4, smul_apply, e5, smul_eq_mul]
    rw [e2, ← mul_assoc, ← mul_assoc, hcc, one_mul]

end GeneralLinearForms.Proofs₂.OneVariableFourierTransform

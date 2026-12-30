import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.TateIntegrals.AdditiveKernel

open Filter Complex MeasureTheory Set
open FourierTransform
open scoped ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.TateConditionalConvergence
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.JacquetIntertwiningConstant

variable {𝕜 : Type} [RCLike 𝕜]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

section inv
open GeneralLinearForms.Proofs₂.OneVariableFourierTransform
attribute [local instance] GeneralLinearForms.Proofs₂.OneVariableFourierTransform.innerProductStructure

lemma int_A (g : 𝕜 → ℂ) : Integrable (fun v => g (A v)) (volume : Measure 𝕜) ↔ Integrable g (volume : Measure 𝕜) := by
  have h1 : (fun v => g (A v)) = (fun w => g ((-(dd 𝕜 : ℝ)) • w)) ∘ (RCLike.conjLIE (K := 𝕜)) := rfl
  rw [h1, (RCLike.conjLIE (K := 𝕜)).measurePreserving.integrable_comp_emb
    (RCLike.conjLIE (K := 𝕜)).toHomeomorph.measurableEmbedding]
  exact integrable_comp_smul_iff volume g (neg_ne_zero.2 GeneralLinearForms.Proofs₂.OneVariableFourierTransform.dpos.ne')

theorem inversion (μ : Measure 𝕜) (hSD : IsSelfDualMeasure μ) (h : 𝕜 → ℂ) (x : 𝕜) (h1 : Integrable h μ) (h2 : Integrable (F1 μ h) μ)
    (h3 : ContinuousAt h (-x)) : F1 μ (F1 μ h) x = h (-x) := by
  obtain ⟨hμ, hG⟩ := hSD
  have hc : μ = μ.addHaarScalarFactor volume • (volume : Measure 𝕜) :=
    Measure.isAddLeftInvariant_eq_smul μ volume
  set c := μ.addHaarScalarFactor (volume : Measure 𝕜) with hcd
  rw [hc] at hG h1 h2 ⊢
  have hcc := csq c hG
  have c0 : c ≠ 0 := by
    rintro e; rw [e] at hcc; simp at hcc
  have c0' : (c : ℂ) ≠ 0 := by exact_mod_cast c0
  have i1 : Integrable h (volume : Measure 𝕜) := by
    have := h1.smul_measure_nnreal (c := c⁻¹)
    rwa [smul_smul, inv_mul_cancel₀ c0, one_smul] at this
  have e0 : F1 (c • (volume : Measure 𝕜)) h = fun y => (fun u => (c : ℂ) * 𝓕 h u) (A y) := by
    funext y; exact f1_eq c h y
  have i2 : Integrable (𝓕 h) (volume : Measure 𝕜) := by
    have := h2.smul_measure_nnreal (c := c⁻¹)
    rw [smul_smul, inv_mul_cancel₀ c0, one_smul, e0] at this
    have t := ((int_A (fun u => (c : ℂ) * 𝓕 h u)).1 this).const_mul (c : ℂ)⁻¹
    simpa [← mul_assoc, inv_mul_cancel₀ c0'] using t
  rw [f1_eq, e0, four_comp (fun u => (c : ℂ) * 𝓕 h u) x]
  have e2 : 𝓕 (fun u => (c : ℂ) * 𝓕 h u) x = c * h (-x) := by
    have e6 := i1.fourierInv_fourier_eq i2 h3
    rw [Real.fourierInv_eq_fourier_neg, neg_neg] at e6
    rw [← e6, Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
    congr 1; funext v; simp only [smul_eq_mul]; ring
  rw [e2, ← mul_assoc, ← mul_assoc, hcc, one_mul]
end inv

def DirectionalDerivative₂ (β : 𝕜 → ℂ) (v u : 𝕜) : ℂ := deriv (fun r : ℝ => β (u + (r : 𝕜) * v)) 0

lemma hasLineDerivAt_fderiv_of_Bp {β : 𝕜 → ℂ} (hβ : IsSmoothCompactlySupported β) (v u : 𝕜) : HasLineDerivAt ℝ β (fderiv ℝ β u v) u v :=
  ((hβ.1.differentiable (by simp)) u).hasFDerivAt.hasLineDerivAt v

lemma Dv_eq_fderiv {β : 𝕜 → ℂ} (hβ : IsSmoothCompactlySupported β) (v u : 𝕜) : DirectionalDerivative₂ β v u = fderiv ℝ β u v := by
  have h0 : HasDerivAt (fun t : ℝ => β (u + t • v)) (fderiv ℝ β u v) 0 := hasLineDerivAt_fderiv_of_Bp hβ v u
  have := h0.deriv
  simp only [RCLike.real_smul_eq_coe_mul] at this
  exact this

lemma Bp_Dv_of_Bp {β : 𝕜 → ℂ} (hβ : IsSmoothCompactlySupported β) (v : 𝕜) : IsSmoothCompactlySupported (DirectionalDerivative₂ β v) := by
  have e : DirectionalDerivative₂ β v = fun u => fderiv ℝ β u v := funext (Dv_eq_fderiv hβ v)
  rw [e]
  exact ⟨(hβ.1.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const, hβ.2.fderiv_apply ℝ v⟩

lemma integrable_of_bump {β : 𝕜 → ℂ} (hβ : IsSmoothCompactlySupported β) (μ : Measure 𝕜) [μ.IsAddHaarMeasure] : Integrable β μ :=
  hβ.1.continuous.integrable_of_hasCompactSupport hβ.2

lemma integral_Dv_eq_zero {β : 𝕜 → ℂ} (hβ : IsSmoothCompactlySupported β) (v : 𝕜) (μ : Measure 𝕜) [μ.IsAddHaarMeasure] : ∫ u, DirectionalDerivative₂ β v u ∂μ = 0 := by
  have := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := μ) (f := β) (f' := DirectionalDerivative₂ β v)
    (g := fun _ => (1 : ℂ)) (g' := fun _ => 0) (v := v) (B := ContinuousLinearMap.mul ℝ ℂ)
    (by simpa using integrable_of_bump (Bp_Dv_of_Bp hβ v) μ) (by simp) (by simpa using integrable_of_bump hβ μ)
    (fun x _ => by rw [Dv_eq_fderiv hβ]; exact hasLineDerivAt_fderiv_of_Bp hβ v x) (fun x _ => by simpa using (hasFDerivAt_const (𝕜 := ℝ) (1 : ℂ) x).hasLineDerivAt v)
  simpa using this.symm

lemma exists_schwartzMap_eq_of_bump {β : 𝕜 → ℂ} (hβ : IsSmoothCompactlySupported β) : ∃ Φ : SchwartzMap 𝕜 ℂ, (Φ : 𝕜 → ℂ) = β := ⟨hβ.2.toSchwartzMap hβ.1, rfl⟩

lemma bump_translate {β : 𝕜 → ℂ} (hβ : IsSmoothCompactlySupported β) (τ : 𝕜) : IsSmoothCompactlySupported (fun t => β (t + τ)) :=
  ⟨hβ.1.comp (contDiff_id.add contDiff_const), hβ.2.comp_homeomorph (Homeomorph.addRight τ)⟩

lemma F1_tr (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (f : 𝕜 → ℂ) (τ y : 𝕜) : F1 μ (fun t => f (t + τ)) y = ek (-(τ * y)) * F1 μ f y := by
  unfold F1
  rw [← integral_add_right_eq_self (fun t => f t * ek (t * y)) τ, ← integral_const_mul]
  congr 1; funext t
  have e : ek (-(τ * y)) * ek (τ * y) = 1 := by rw [← addChar_map_add₂, neg_add_cancel, addChar_zero₄]
  rw [add_mul, addChar_map_add₂]
  calc _ = (ek (-(τ * y)) * ek (τ * y)) * (f (t + τ) * ek (t * y)) := by rw [e, one_mul]
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.TateConditionalConvergence

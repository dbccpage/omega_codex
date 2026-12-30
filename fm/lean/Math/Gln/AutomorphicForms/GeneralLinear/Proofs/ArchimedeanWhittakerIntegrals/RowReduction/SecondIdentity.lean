import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.InductiveIdentity

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap ContDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.RowReductionSecondIdentity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}

def eV : (𝕜 × (Fin (l + 1) → 𝕜)) ≃L[ℝ] (Fin (l + 2) → 𝕜) := (Fin.consLinearEquiv ℝ (fun _ : Fin (l + 2) => 𝕜)).toContinuousLinearEquiv

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem gam (hsek : ArchimedeanRankinSelberg.SchwartzMulCharacter) (μ : Measure 𝕜) (hμ : μ.IsAddHaarMeasure) (l : ℕ) : ∃ γ : 𝓢(Fin (l + 1) → 𝕜, ℂ), ∫ c, γ c * ek (c 0) ∂(Measure.pi fun _ : Fin (l + 1) => μ) = 1 := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  let f : ContDiffBump (0 : Fin (l + 1) → 𝕜) := ⟨1, 2, one_pos, one_lt_two⟩
  have hs : HasCompactSupport fun x => ((f x : ℝ) : ℂ) := f.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
  have hc : ContDiff ℝ ∞ fun x => ((f x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp f.contDiff
  let lam : (Fin (l + 1) → 𝕜) →L[ℝ] ℝ := (-(2 * Real.pi * dd 𝕜)) • (RCLike.reCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (l + 1) => 𝕜) 0))
  obtain ⟨Y, hY⟩ := hsek (Fin (l + 1) → 𝕜) (hs.toSchwartzMap hc) lam
  have pos : 0 < ∫ x, f x ∂(Measure.pi fun _ : Fin (l + 1) => μ) := f.integral_pos
  set κ : ℝ := ∫ x, f x ∂(Measure.pi fun _ : Fin (l + 1) => μ) with hκ
  refine ⟨((κ : ℂ)⁻¹) • Y, ?_⟩
  have e : ∀ c : Fin (l + 1) → 𝕜, (((κ : ℂ)⁻¹) • Y) c * ek (c 0) = (κ : ℂ)⁻¹ * ((f c : ℝ) : ℂ) := fun c => by
    have h1 : (((κ : ℂ)⁻¹) • Y) c = (κ : ℂ)⁻¹ * Y c := rfl
    have h2 : (hs.toSchwartzMap hc) c = ((f c : ℝ) : ℂ) := rfl
    have h3 : lam c = -(2 * Real.pi * dd 𝕜) * RCLike.re (c 0) := rfl
    rw [h1, hY, h2, h3]
    unfold ek
    rw [mul_assoc, mul_assoc, ← Complex.exp_add]
    have : ((-(2 * Real.pi * (dd 𝕜 : ℝ)) * RCLike.re (c 0) : ℝ) : ℂ) * I + 2 * (Real.pi : ℂ) * I * (dd 𝕜 : ℂ) * ((RCLike.re (c 0) : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [this, Complex.exp_zero, mul_one]
  simp_rw [e]
  have e2 : ∫ c, ((f c : ℝ) : ℂ) ∂(Measure.pi fun _ : Fin (l + 1) => μ) = (κ : ℂ) := integral_ofReal
  rw [integral_const_mul, e2, inv_mul_cancel₀]
  exact_mod_cast pos.ne'

theorem main : ArchimedeanRankinSelberg.SchwartzTensorProduct → ArchimedeanRankinSelberg.SchwartzMulCharacter → St_q1 → LeftIntegralEvaluation → RightIntegralFourierEvaluation → St_q2 := by
  intro hsten hsek hq1 hL hR 𝕜 _ _ _ μ hSD l W kL kR hW hkL hkR hFE a α
  have hμ := hSD.1
  obtain ⟨γ, hγ⟩ := gam hsek μ hμ l
  obtain ⟨Z, hZ⟩ := hsten 𝕜 (Fin (l + 1) → 𝕜) α γ
  set Φ : 𝓢(Fin (l + 2) → 𝕜, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (eV (𝕜 := 𝕜) (l := l)).symm Z with hΦ
  have e1 : ∀ (t : 𝕜) (c : Fin (l + 1) → 𝕜), Φ (Fin.cons t c) = α t * γ c := fun t c => by
    have : Φ (Fin.cons t c) = Z (eV.symm (eV (t, c))) := rfl
    rw [this, ContinuousLinearEquiv.symm_apply_apply, hZ]
  have e2 : ph μ Φ = α := by
    funext t
    unfold ph
    simp_rw [e1, mul_assoc]
    rw [integral_const_mul, hγ, mul_one]
  have h1 := hq1 𝕜 μ hSD (l + 1) W kL kR hW hkL hkR hFE a Φ ShiftedStandardRows
  rw [hL 𝕜 μ hμ l W kL hW hkL a Φ, hR 𝕜 μ hSD l W kR hW hkR a Φ, e2] at h1
  exact h1

end GeneralLinearForms.Proofs₂.RowReductionSecondIdentity

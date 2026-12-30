import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.GeneralLinearGroup
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.Determinant

open MeasureTheory Set Matrix GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.GodementJacquet GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration
open scoped ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.GeneralLinearHaarMeasure
open GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.GeneralLinearHaarMeasure₂

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ}

theorem glMeasure_eq_nu (μ : Measure 𝕜) (hU : ∀ᵐ x ∂muM μ n n, IsUnit (of x)) : mG μ n = nu μ := by
  have h1 : mG μ n = (rho μ).map gm := rfl
  rw [h1, ← map_nu μ hU, Measure.map_map GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_meas me.measurable]
  have : (gm ∘ (e : GL (Fin n) 𝕜 → Mx n 𝕜)) = id := by
    funext u
    exact GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_eq u rfl
  rw [this, Measure.map_id]

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.St_lin → ArchimedeanRankinSelberg.St_hg := by
  intro _ hlin 𝕜 _ _ _ μ hμ n
  obtain ⟨hU, -, hl, hr⟩ := hlin 𝕜 μ hμ n n
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have j1 : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := inferInstance
  have j2 : SigmaFinite (Measure.pi fun _ : Fin n => μ) := inferInstance
  have j3 : (muM μ n n).IsAddHaarMeasure := by unfold muM; infer_instance
  have hL : ∀ g : GL (Fin n) 𝕜, (nu μ).map (g * ·) = nu μ := fun g => left μ hU g (hl g)
  have hH : (nu (n := n) μ).IsHaarMeasure := haar μ hU hL
  have hlin2 : ∀ F : GL (Fin n) 𝕜 → ℝ≥0∞, Measurable F → ∫⁻ x, F x ∂mG μ n = ∫⁻ x, F (gm x) * ENNReal.ofReal ((md (of x).det)⁻¹ ^ n) ∂muM μ n n := by
    intro F hF
    have hρ : Measurable fun x : Mx n 𝕜 => ENNReal.ofReal ((md (of x).det)⁻¹ ^ n) := wm.ennreal_ofReal
    unfold mG
    rw [lintegral_map hF GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_meas]
    refine (lintegral_withDensity_eq_lintegral_mul _ hρ (hF.comp GeneralLinearForms.Proofs₂.LastRowIntegrationFormula.gm_meas)).trans ?_
    congr 1; funext x; simp [mul_comm]
  rw [glMeasure_eq_nu μ hU] at *
  have hne : nu (n := n) μ ≠ 0 := by
    intro h0
    have := isOpen_univ.measure_pos (nu (n := n) μ) ⟨1, trivial⟩
    rw [h0] at this; simp at this
  exact ⟨inferInstance, hne, fun g => ⟨hL g, right μ hU g (hr g)⟩, fun F => ⟨int_iff μ hU F, int_eq μ hU F⟩, hlin2⟩

end GeneralLinearForms.Proofs₂.GeneralLinearHaarMeasure

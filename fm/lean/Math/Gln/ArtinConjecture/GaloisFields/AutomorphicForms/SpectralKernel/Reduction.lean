import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.Averaging
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureAveraging
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities
open LocalCorrespondence (lf)

theorem assemble : J := by
  intro hP hM hR hL hT ha hb htr a ε rec hrec k _ _ r Z hr
  obtain ⟨j₁, hj₁⟩ := hM ha k r Z hr
  obtain ⟨j₂, hj₂⟩ := hR hT ha hb htr a ε rec hrec k r Z hr
  refine ⟨max j₁ j₂, ?_⟩
  intro Sg T h₀ U μ hTS hUnr hmeas hHaar hUo hUc hinvT h27 h31
  have H : SobolevTestHypotheses Z (max j₁ j₂) Sg T h₀ := ⟨hTS, hUnr, hmeas, hinvT, h27, h31⟩
  obtain ⟨ν₀, K, hfin, hKm, hX, hInt⟩ := hj₁ Sg T h₀ (hyp_mono Z H (le_max_left _ _))
  have hRel := hj₂ Sg T h₀ ν₀ K (hyp_mono Z H (le_max_right _ _)) hfin hKm hX hInt
  refine ⟨ν₀, fun x y => K x (leftCosetIndicator U y) / (μ U).toReal, hfin, ?_, ?_, ?_, ?_⟩
  · intro y; exact (hKm _ (ind_lc hUo y) (ind_cs hUc y)).div_const _
  · intro x y u hu; simp only [ind_mul hu]
  · filter_upwards [hRel] with x hx
    obtain ⟨S, hS, hloc⟩ := hx
    refine ⟨S, hS, fun w σ y hSP hgen => ?_⟩
    obtain ⟨σ', hd, hok⟩ := hloc w σ hSP
    have hψ := (hP k r Z).1 w.1
    exact div_const_mem_whittakerModel₂ _ (hL k r T w (Z.ψl w.1) σ σ' (K x) U hr hψ.1 hψ.2 hgen hd hok hUo hUc y)
  · intro h hcs hinv ν d hSM
    have heq : ∀ x, ∫ y, h y * (K x (leftCosetIndicator U y) / (μ U).toReal) ∂μ = K x h :=
      fun x => invariantSumOfCosetIndicators_holds k r T U μ hHaar hUo hUc (K x) h hcs hinv
    obtain ⟨hi, hF⟩ := hInt h (lc_of_inv hUo hinv) hcs ν d hSM
    simp only [heq]
    exact ⟨hi, hF⟩
end ArtinGaloisProofs.SpectralMeasureAveraging

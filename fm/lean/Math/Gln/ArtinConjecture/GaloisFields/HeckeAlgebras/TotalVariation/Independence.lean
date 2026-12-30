import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.TotalVariation.EnlargingPlaces
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
noncomputable section
open DworkFamily.St ArtinGalois.AdelicMeasuresSpectralDensities ArtinGaloisProofs.SpectralMeasureTransport

theorem ArtinGalois.AutomorphicHeckeAnalysis.SpectralTotalVariation.totalVariationIndepOfPlaces_holds : ArtinGalois.AutomorphicHeckeAnalysis.SpectralTotalVariation.TotalVariationIndepOfPlaces := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SpectralTotalVariation.TotalVariationIndepOfPlaces
  intro hT hN hTr hF hXM hSM k _ _ r Z hr
  obtain ⟨j, C, hj⟩ := hSM k r Z hr
  refine ⟨j, fun Sg Sg' w L B ν ν' d d' hU hU' hH hH' hL hLev hB hSob h h' => ?_⟩
  obtain ⟨ν₁, d₁, h₁, e₁⟩ := transport Z hXM Finset.subset_union_left h
  obtain ⟨ν₂, d₂, h₂, e₂⟩ := transport Z hXM (Finset.subset_union_right (s₁ := Sg)) h'
  rw [← e₁, ← e₂]
  have uniq := (hj (Sg ∪ Sg') w L B (unr_mono Z Finset.subset_union_left hU)
    (mem_hilbertSpace_mono Z Finset.subset_union_left hH) hL hLev hB hSob).2 ν₁ d₁ ν₂ d₂ h₁ h₂
  have := h₁.1
  have := h₂.1
  exact totalVariation_eq_of_integral_eq h₁.2.1 h₂.2.1 h₁.2.2.1 h₂.2.2.1 uniq

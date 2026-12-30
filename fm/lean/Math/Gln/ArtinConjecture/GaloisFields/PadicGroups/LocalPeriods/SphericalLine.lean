import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.PeriodKirillovLinearity
import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalPeriods.SphericalAverageIdentity
set_option autoImplicit false
open NumberField MeasureTheory
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodKirillovAdditivity.sphLine2_holds : ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodKirillovAdditivity.SphLine2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.InertPeriodKirillovAdditivity.SphLine2 ArtinGalois.AutomorphicHeckeAnalysis.SphericalLineInertInputs.SphLine
  intro hKI hPL hKL a1 a2 a3 a4 a5 a6 a7 a8
  have H1 := hKI a1 a2 a3 a4 a5 a6 a7 a8
  have H2 := hPL a1 a2 a3 a4 a5 a6 a7 a8
  have H3 := hKL a1 a2 a3 a4 a5 a6 a7 a8
  unfold ArtinGalois.SliceCentralCharacter.ForallGlobalChoices ArtinGalois.AsaiFamilyMasses.ForallTwistData at *
  intro k _ _ k' L K _ _ hS T gc hb g n O hn
  obtain ⟨κ1, h1⟩ := H1 k k' L K hS T gc hb g n O hn
  obtain ⟨κ2, h2⟩ := H2 k k' L K hS T gc hb g n O hn
  obtain ⟨κ3, h3⟩ := H3 k k' L K hS T gc hb g n O hn
  refine ⟨max κ1 (max κ2 κ3), fun κ hκ Tw hN S hY v hv h i τ π hM φ σ hF hL t W hW X hX => ?_⟩
  have e1 := h1 κ (by omega) Tw hN S hY v hv h i τ π hM φ σ hF hL
  have e2 := h2 κ (by omega) Tw hN S hY v hv h i τ π hM φ σ hF hL
  have e3 := h3 κ (by omega) Tw hN S hY v hv h i τ π hM φ σ hF hL
  exact ArtinGaloisProofs.SphericalLine₂.core (g.Qi v h) σ e2 e3 e1.1 t W hW X hX

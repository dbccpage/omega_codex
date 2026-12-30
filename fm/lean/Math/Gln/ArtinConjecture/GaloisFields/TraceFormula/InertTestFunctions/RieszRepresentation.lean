import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.RieszHypotheses
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactors.GammaIsomorphismInvariance
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertRieszRepresentative
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

theorem isInertBesselWhittakerVector_congr {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {n : ℕ} (v : (places k).V)
    (h : ¬ (places k).split v) (Φv : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ)
    (σ σ' : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)) (W : (g.Qi v h).x.G (2 * n + 1) → ℂ)
    (e : σ.Wh (g.Qi v h).Dx.ψ = σ'.Wh (g.Qi v h).Dx.ψ) (hW : IsInertRepresentingWhittakerVector g v h Φv σ W) : IsInertRepresentingWhittakerVector g v h Φv σ' W := by
  unfold IsInertRepresentingWhittakerVector at hW ⊢
  rw [← e]
  exact hW

end ArtinGaloisProofs.InertRieszRepresentative

theorem ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.rieszI2_holds : ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.RieszI2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence.RieszI2
  intro hl hiso
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Uw.RieszI
  intro hH
  have hl' := hl hH
  unfold ArtinGalois.SliceCentralCharacter.ForallGlobalChoices ArtinGalois.AsaiFamilyMasses.ForallTwistData at hl' ⊢
  intro k _ _ k' L K _ _ hS T gc hB g n O hn κ Tw hTw S hY i τ v hv h
  by_cases hex : ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)),
      ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces.IsFormOfMember τ φ ∧ ArtinGalois.Aut.Loc (g.Qi v h).w φ σ
  · obtain ⟨φ₀, σ₀, hM₀, hL₀⟩ := hex
    obtain ⟨b, Wb, hWb, hK, -⟩ := hl' k k' L K hS T gc hB g n O hn κ Tw hTw S hY i τ v hv h φ₀ σ₀ hM₀ hL₀
    refine ⟨Wb, fun φ σ hM hL => ?_⟩
    have e : σ₀.Wh (g.Qi v h).Dx.ψ = σ.Wh (g.Qi v h).Dx.ψ :=
      ArtinGaloisProofs.GammaFactorOfParameter.whittakerModel_eq_of_iso₄ (hiso k Tw n i τ (g.Qi v h).w φ₀ φ σ₀ σ hM₀ hM hL₀ hL) _
    exact ArtinGaloisProofs.InertRieszRepresentative.isInertBesselWhittakerVector_congr g v h _ σ₀ σ Wb e ⟨hWb, hK⟩
  · exact ⟨0, fun φ σ hM hL => (hex ⟨φ, σ, hM, hL⟩).elim⟩

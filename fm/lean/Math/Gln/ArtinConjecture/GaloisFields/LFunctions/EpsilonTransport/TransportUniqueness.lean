import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ParameterTransport
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ConjugateTransport.WhittakerModels
set_option autoImplicit false
open scoped Classical
theorem ArtinGalois.AutomorphicHeckeAnalysis.EpsilonParameterInputs.transport_unique_up_to_iso_holds : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonParameterInputs.EpsilonFactorTransportUnique := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.EpsilonParameterInputs.EpsilonFactorTransportUnique
  intro k _ _ w r σb σ₂ σ₂' h h' D m τ s
  have i1 := ArtinGaloisProofs.ConjugateCompletionIso.isIsomorphicIrrep_transport w σb σ₂ h
  have i2 := ArtinGaloisProofs.ConjugateCompletionIso.isIsomorphicIrrep_transport w σb σ₂' h'
  have hL : LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ₂ = LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ₂' := by
    funext P Pd ε
    exact propext
      ⟨fun hh => ArtinGaloisProofs.ConjugateCompletionIso.le_imp D τ _ _ i2
          (ArtinGaloisProofs.ConjugateCompletionIso.le_imp D τ _ _ (ArtinGaloisProofs.ConjugateCompletionIso.isIsomorphicIrrep_symm i1) hh),
        fun hh => ArtinGaloisProofs.ConjugateCompletionIso.le_imp D τ _ _ i1
          (ArtinGaloisProofs.ConjugateCompletionIso.le_imp D τ _ _ (ArtinGaloisProofs.ConjugateCompletionIso.isIsomorphicIrrep_symm i2) hh)⟩
  let f : ((ℂ → ℂ) → (ℂ → ℂ) → (ℂ → ℂ) → Prop) → ℂ := fun L =>
    if hx : ∃ P Pd ε : ℂ → ℂ, L P Pd ε ∧ ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors (LocalCorrespondence.lf w) P Pd ε then
      hx.choose_spec.choose_spec.choose s else 0
  show f (LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ₂) = f (LocalCorrespondence.HasLocalLAndEpsilonFactors D τ σ₂')
  rw [hL]

import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonTransport.FunctionalEquation
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonTransport.ConjugatePlace
set_option autoImplicit false
open NumberField IsDedekindDomain

theorem ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces.epsilon_transport_conjugatePlace_holds : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces.EpsilonFactorConjugateTransport := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.EpsilonContinuityPieces.EpsilonFactorConjugateTransport
  intro k _ _ w D N τ
  have hg := ArtinGaloisProofs.LocalEquationTransport.good_conjugateCompletionEquiv w
  refine ⟨ArtinGaloisProofs.LocalEquationTransport.pD hg D, ArtinGaloisProofs.LocalEquationTransport.pI _ hg.c τ, fun r σb σ₂ hT s => ?_⟩
  rw [ArtinGaloisProofs.LocalEquationTransport.eps_eq hg D τ σb s]
  exact (ArtinGaloisProofs.LocalEquationTransport.eps_iso D τ _ σ₂ (ArtinGaloisProofs.ConjugateCompletionIso.isIsomorphicIrrep_transport w σb σ₂ hT) s).symm

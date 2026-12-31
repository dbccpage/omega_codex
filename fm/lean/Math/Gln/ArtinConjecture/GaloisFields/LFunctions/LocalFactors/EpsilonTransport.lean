import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.TwistHypotheses
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactors.EpsilonConjugatePlace
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.EpsilonTwistInputs.epsilonConjTransport_holds : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonTwistInputs.EpsilonConjTransport := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.EpsilonTwistInputs.EpsilonConjTransport
  intro k _ _ w D
  obtain ⟨D', hD'⟩ := ArtinGaloisProofs.EpsilonFactorTransport.exD w D
  refine ⟨D', fun a ε rr hI r σb σ₂ h => ⟨ArtinGaloisProofs.EpsilonFactorTransport.gen_tr w h, fun Φ Φ' hΦ hΦ' s => ?_⟩⟩
  obtain ⟨X, hN, hρ⟩ := ArtinGaloisProofs.EpsilonFactorTransport.res_full w hI h
  exact ArtinGaloisProofs.EpsilonFactorTransport.eps_full w _ _ X hN hρ hI D D' hD' Φ Φ' hΦ hΦ' s

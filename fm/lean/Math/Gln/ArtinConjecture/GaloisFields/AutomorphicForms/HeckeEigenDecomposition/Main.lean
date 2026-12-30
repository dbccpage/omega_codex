import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HeckeEigenDecomposition.HeckePairing
import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part20
set_option autoImplicit false

theorem ArtinGalois.ConditionalImplications.spectralFinitenessOfHeckePairing_holds : ArtinGalois.ConditionalImplications.SpectralFinitenessOfHeckePairing := by
  unfold ArtinGalois.ConditionalImplications.SpectralFinitenessOfHeckePairing
  intro hP
  exact ArtinGaloisProofs.HeckeFiniteDecomposition.head_of
    (fun k _ _ N Sg F A a π hN hAdm hF hA hW => hP k N Sg F A a π hN hAdm hF hA hW)

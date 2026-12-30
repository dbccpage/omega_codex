import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Slices.DecayReduction
set_option autoImplicit false
open scoped Classical
noncomputable section

theorem ArtinGalois.AutomorphicHeckeAnalysis.SD.j_holds : ArtinGalois.AutomorphicHeckeAnalysis.SD.J := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SD.J
  intro hP hI
  exact ArtinGaloisProofs.SliceMajorantDecay.slice_decay_of_pieces ArtinGaloisProofs.SliceMajorantDecay.kDom hP hI

theorem ArtinGalois.AutomorphicHeckeAnalysis.SD.xDom_holds : ArtinGalois.AutomorphicHeckeAnalysis.SD.DifferentiationUnderIntegralClaim := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SD.DifferentiationUnderIntegralClaim
  exact ArtinGaloisProofs.SliceMajorantDecay.kDom

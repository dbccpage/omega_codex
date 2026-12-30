import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.BoundedPreimage
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.AxSenTateParts
set_option autoImplicit false

theorem ArtinGalois.PadicHodgeTateDualityStatements.gammaSubOneBoundedInverseAllPrimes_holds : ArtinGalois.PadicHodgeTateDualityStatements.GammaSubOneBoundedInverseAllPrimes := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.GammaSubOneBoundedInverseAllPrimes
  intro q _
  unfold ArtinGalois.CyclotomicTiltDescent.GammaSubOneBoundedInverse
  intro z hz _ γ m hm h1 h2 x k hx hk
  exact ArtinGaloisProofs.CyclotomicTiltValuation.main hz hm h1 h2 x k hx hk

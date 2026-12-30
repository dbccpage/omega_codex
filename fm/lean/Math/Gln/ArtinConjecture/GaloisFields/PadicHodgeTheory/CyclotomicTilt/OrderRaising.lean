import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicTilt.OrderRaisingBound
set_option autoImplicit false

theorem ArtinGalois.PadicHodgeTateDualityStatements.gammaSubOneRaisesOrderAllPrimes_holds : ArtinGalois.PadicHodgeTateDualityStatements.GammaSubOneRaisesOrderAllPrimes := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.GammaSubOneRaisesOrderAllPrimes
  intro q _
  unfold ArtinGalois.CyclotomicTiltDescent.GammaSubOneRaisesOrder
  intro z hz _ γ m _ hε _ x k hx hk
  exact ArtinGaloisProofs.CyclotomicTiltDivisibility.part1 hz hε x k hx hk

import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.StandardData
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AbelianisedFunctions
set_option autoImplicit false
set_option maxSynthPendingDepth 3

theorem ArtinAllFieldsProofs.Z.G.hSIntegralAll_holds : ArtinAllFieldsProofs.Z.G.KatzMeasureIntegralAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.KatzMeasureIntegralAllPrimes
  intro p _
  exact ArtinAllFieldsLemmas.KatzIntegralRiemannSums.main p (ArtinAllFieldsProofs.Z.G.stdOfBaseAll_holds p)

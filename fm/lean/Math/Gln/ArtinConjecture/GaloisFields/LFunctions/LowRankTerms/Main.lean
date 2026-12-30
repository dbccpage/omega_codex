import Gln.ArtinConjecture.GaloisFields.LFunctions.LowRankTerms.ResidueBound
set_option autoImplicit false
namespace ArtinGalois.AutomorphicHeckeAnalysis.Pl
theorem j4_holds : J4 := by
  unfold J4
  intro hT2 hCP hMP hM hRE
  exact ArtinGaloisProofs.LowRankBound.red hM (ArtinGaloisProofs.LowRankBound.meanBound_of_maxPrinciple hM hT2 hMP (ArtinGaloisProofs.LowRankBound.resBd_of hCP hRE))
end ArtinGalois.AutomorphicHeckeAnalysis.Pl

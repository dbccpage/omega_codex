import Gln.ArtinConjecture.GaloisFields.LFunctions.ForestBound.PowerCount
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairFactors.RegularityAndShear
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairFactors.AbsoluteBounds
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairFactors.SameGroupMeasurability
import Gln.ArtinConjecture.GaloisFields.LFunctions.Continuation.Symmetries
set_option autoImplicit false
namespace ArtinGalois.MeanValueTheory

theorem rest_holds : ArtinGalois.MeanValueTheory.Rest := fun hT =>
  ArtinGaloisProofs.A6Rest.rest_main ArtinGalois.FactorConvergenceClaims.fReg_holds ArtinGalois.FactorConvergenceClaims.fLeg_holds ArtinGalois.FactorConvergenceClaims.fMeasN_holds (ArtinGalois.MeanValueTheory.choiceEx_holds hT) hT

end ArtinGalois.MeanValueTheory

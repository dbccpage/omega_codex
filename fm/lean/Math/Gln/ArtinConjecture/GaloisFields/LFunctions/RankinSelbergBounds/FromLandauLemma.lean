import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.FromAbsoluteConvergence
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.LandauLemma
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.PW
def LogDerivBoundOfLandau : Prop := ArtinGalois.LandauGramTools.LandauLogDerivative → FirstPartOfContinuation
end ArtinGalois.PW

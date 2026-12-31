import Gln.ArtinConjecture.GaloisFields.LFunctions.PairFactors.SameGroup
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairFactors.Measurability
set_option autoImplicit false
namespace ArtinGalois.FactorConvergenceClaims

theorem fSame_holds : ArtinGalois.FactorConvergenceClaims.CommonShiftFactors := ArtinGaloisProofs.FactorSameGroup.fSame_core

theorem fMeasN_holds : ArtinGalois.FactorConvergenceClaims.FMeasN := ArtinGaloisProofs.FactorSameGroup.fMeasN_core

end ArtinGalois.FactorConvergenceClaims

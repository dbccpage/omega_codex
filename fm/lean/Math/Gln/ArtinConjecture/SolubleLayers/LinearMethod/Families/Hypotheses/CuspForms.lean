import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.GammaFactors.Coprime
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.TwistsExist
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.RankOneCompatibility
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.AlgebraicCharacters
namespace ArtinGalois.Z
export ArtinGalois.ZZ (IsType IsOverTotallyComplexField epsF gamInf IsDual)
end ArtinGalois.Z

namespace ArtinSoluble.L.Fam.Partner
open ArtinGalois.ZZ
open ArtinGalois.Z (epsF)
theorem twEx : TwEx := X.D10.TwEx_holds
theorem avLoc : AvatarLocalAgreement := X.D10.avatarLocalAgreement_holds
theorem lamEx : LamEx := X.D10.LamEx_holds
theorem cuspForm_hypothesis_holds : HeckePolynomialsCoprime := X.d10.gammaFactor_coprimality_holds
end ArtinSoluble.L.Fam.Partner

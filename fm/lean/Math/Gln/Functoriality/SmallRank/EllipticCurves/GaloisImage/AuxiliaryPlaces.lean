import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.InertTraceZeroPlace
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.FrobeniusSquareRoots
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace EllipticTateModule

theorem li1 (hI : T.AbelianInertiaImages) : T.UnramifiedLocalIsomorphism := InertPlaceTraceZero.li1 hI

theorem li2 (hI : T.AbelianInertiaImages) : T.CharactersAgreeInertiaFrobenius := ⟨InertPlaceTraceZero.local_character_ext_of_inertia_frobenius hI, InertPlaceTraceZero.monomial_centralizer_of_le, InertPlaceTraceZero.monomial_base_change⟩

theorem frobeniusSqrtAndRootsOfUnity_of_inertia (hI : T.AbelianInertiaImages) : T.FrobeniusSqrtAndRootsOfUnity :=
  ⟨InertPlaceTraceZero.exists_field_frobenius_sqrt_of_split hI, InertPlaceTraceZero.exists_field_rootsOfUnity_sq_eq_one, InertPlaceTraceZero.quadratic_adjoin_sqrt_imaginary_or_real⟩

theorem v2 (hCh : Chebotarev) (hX : T.TateModuleExistence) (hD : T.TateDeterminantCyclotomic) : T.V2 := InertPlaceTraceZero.v2 hCh hX hD

end EllipticTateModule

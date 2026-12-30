import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PrincipalDivisorTransfer.TowerLemmas
import Gln.AnabelianGeometry.Foundations.FieldTheory.SubgroupCorrespondence.Open
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Main
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Degree

namespace PadicSections
namespace G

theorem preservesPrincipalDivisorsOddChar_of_kummerCovers (hgb : KummerGenusLowerBound) (hP : PrimeDegreeFunctionLemma) (hpr : PrimeDegreesGenerate) (hbin : PartnerKummerCoversBothWays) :
    PreservesPrincipalDivisorsOddChar :=
  preservesPrincipalDivisors_of_towerFields reducedPrincipalDivisorsGenerate_holds hgb hP hpr placeBijectionPreservesDegree_holds constantExtensionIsFunctionField₃_holds principalDivisorsOnPlaces_holds
    placeRestrictionSurjective₂_holds partner_isOpen_of_isOpen (inducedPlaceBijection₂_of partner_isOpen_of_isOpen) hbin

end G
end PadicSections

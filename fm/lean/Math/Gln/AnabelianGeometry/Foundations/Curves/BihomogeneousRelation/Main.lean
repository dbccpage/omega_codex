import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.Elimination.Main
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.Part01
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.Conclusion
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.ZeroCase
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.Krull
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.DenominatorNonzero
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.NonvanishingPoint
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.OnePlace
import Gln.AnabelianGeometry.Foundations.Curves.PrimeSpecialization.Main

namespace PadicSections
namespace G

theorem e2Claim_holds : E2Claim :=
  e2Claim_of eliminationTwoVariableBlocks_holds funFieldTrdegOne_holds
    (saturationNotInPrincipalPrime_of e2Zero_holds e2Krull_holds denominatorProductNeZero_holds
      (e2Deep_of e2SomeNe_holds bihomPrimeAtPlace_holds e2Spec_holds))
    relationOfMemSaturation_holds

end G
end PadicSections

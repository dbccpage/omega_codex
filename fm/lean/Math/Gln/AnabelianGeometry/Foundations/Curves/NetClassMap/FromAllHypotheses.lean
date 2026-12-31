import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.CuttingPolynomials
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.Main
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.NetMain
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.Membership
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.Quotient
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.Part01
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.FiniteStabilizer
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.FiniteValues
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.Combinatorics
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.ReducedPoints
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.MovingPointClasses
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Place
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.BaseClass
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Representatives
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.FiniteVanishing
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Closedness

namespace PadicSections
namespace G

theorem core_of_inputs (p l n : ℕ)
    (hN1 : ∀ (k F : Type) [Field k] [Field F] [Algebra k F], NetExistsOddChar k F p)
    (hX : BihomogeneousCriterion) (hVB : VBlockOut) (hO2 : MovingPointsCommonClass)
    (hM : MovingClassesMatch) (hN : NetNoBihomPrime) (hA : MovingClassDegreeZero) (hE : EvaluationFormNonzeroAlmostAll)
    (h1 : IndexBihomPolynomials) (h2 : IndexConditionAlmostAll) (hf : IndexMeetsFinitelyMany) : FibreDifferenceConclusion p l n :=
  core_of_eq p l n <| coreEq_of p l n hN1 netLevelSubgroupLemma_holds netMapDegreeZero_holds (netLevelSetClosed_of_bihomogeneousCriterion hX)
    (finiteClassStabilizer_of_inputs hVB hO2)
    (e3Vals_of (netKeyRelation_of_combinatorial_step e2Claim_holds netMapDegreeZero_holds netReducedOfDenominator_holds netCombinatorialStep_holds
      (e3Setup_of hVB (movingPointDegreeZeroClass_of_inputs hVB hO2) funFieldHasPlace_holds degreeZeroClassesAttained_holds picZeroTorsionRepresentatives_holds
        hM evaluationVanishesFinitely_holds
        (existsBihomData_of netReducedOfDenominator_holds (netDifferenceClosed_of_polynomial hX) hN hA hE (bihomPolynomialsCutOut_of h1 h2 hf))))
      netValuesImplication_holds)
    netQuotient_holds

end G
end PadicSections

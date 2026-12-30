import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.NetClassMap.FromAllHypotheses
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DefiningPolynomials
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.ClosedSetData
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.GeometricStatements
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.RelationKey
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValuesStatement
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.ImageMembership
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Quotient
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Part01
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteStabilizer
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValues
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.MovingPoint
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Representatives
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.ReductionFiniteZeros
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Closedness
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Bihomogeneous
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DefiningPolynomials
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

theorem sa_core_of_inputs (p l n : ℕ)
    (hN1 : ∀ (k F : Type) [Field k] [Field F] [Algebra k F], NetExistsOddChar k F p)
    (hX : BihomogeneousCriterion) (hVB : SaVBlockOut) (hO2 : MovingFamilyClassOffLocus)
    (hM : MovingClassesMatch₂) (hN : NetPairLocusNoPrimeComponent) (hA : MovingClassDegreeZero₂) (hE : EvalFormReducesNonzero)
    (h1 : IndexBihomogeneousPolynomials) (h2 : IndexAtAlmostEveryPlace) (hf : IndexMeetsMovingPointsFinitely) : ReducedPolesTransfer p l n :=
  sa_core_of_eq p l n <| sa_coreEq_of p l n hN1 netLevelSubgroupLemma_holds netMapDegreeZero_holds₂ (netMapLocusClosed_of_bihomogeneousCriterion hX)
    (finite_stabilizer_of_classOffLocus hVB hO2)
    (sa_e3Vals_of (fibreDifference_key_relation e2Claim_holds netMapDegreeZero_holds₂ netReducedOfDenominator_holds netCombinatorialStep_holds
      (sa_e3Setup_of hVB (movingPointBaseClassExists_of_classOffLocus hVB hO2) funFieldHasPlace_holds degreeZeroClassesAttained_holds torsionRepresentativesExist_holds
        hM evalFormFiniteZeros_holds
        (sa_existsBihomData_of netReducedOfDenominator_holds (netPairLocusClosed_of_bihomogeneousCriterion hX) hN hA hE (sa_bihomPolynomialsCutOut_of h1 h2 hf))))
      fibreDifference_finite_values)
    fibreDifference_quotient

end G
end PadicSections

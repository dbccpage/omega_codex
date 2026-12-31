import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.Main
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem senFunctions_polynomialFunctionsSpan_holds : PolynomialFunctionStatement p := PolynomialFunctionDifferences.poly_of p (MagnusCoordinates.magnusExpansion_holds₂ p) (frameExists_holds₂ p) (bidegreeSpaceBasicProperties_holds p)
theorem senOperatorBoundFirst_of_traceBound (hB : BoundStatement p) : SenOperatorBoundFirst p := top_s1_of p (SenOperatorExistence.ext_main p) (eigenSpanSpannedByWeightVectors_holds p) (polyDifferenceFiniteDim_holds p)
  (galois_stableUnderOpenSubgroup_holds₂ p) (directionalLeibnizRule_holds₂ p) (bidegreeSpaceBasicProperties_holds p) (senFunctions_polynomialFunctionsSpan_holds p) (w60_P1_of p hB)
theorem senOperatorBoundSecond_of_traceBound (hB : BoundStatement p) (hD : DepthFourStatement p) : SenOperatorBoundSecond p := top_s2_of p (SenOperatorExistence.ext_main p) (eigenSpanSpannedByWeightVectors_holds p)
  (polyDifferenceFiniteDim_holds p) (galois_stableUnderOpenSubgroup_holds₂ p) (directionalLeibnizRule_holds₂ p) (bidegreeSpaceBasicProperties_holds p) (senFunctions_polynomialFunctionsSpan_holds p) (w60_P2_of p hB hD)
theorem inertiaFrobeniusOutsideFiniteSet_of_traceBound (hB : BoundStatement p) (hD : DepthFourStatement p) : GoodnessStatement p := top_good_of p (SenOperatorExistence.ext_main p)
  (eigenSpanSpannedByWeightVectors_holds p) (polyDifferenceFiniteDim_holds p) (galois_stableUnderOpenSubgroup_holds₂ p) (directionalLeibnizRule_holds₂ p) (bidegreeSpaceBasicProperties_holds p) (senFunctions_polynomialFunctionsSpan_holds p) (w60_P3_of p hB hD)
theorem hodgeTateJetsOfOpenSubgroup_of_traceBound (hB : BoundStatement p) (hD : DepthFourStatement p) : HodgeTateJetsOfOpenSubgroup p := hodgeTateJetsOfOpenSubgroup_of_polynomialFunctionsSpan p (SenOperatorExistence.ext_main p)
  (senFunctions_innerNilpotentAlgebraStep_holds p) (FiniteFunctionAlgebra.senOperatorEquivariance_holds p) (weightVectorIsEigenvector_holds p) (eigenSpanSpannedByWeightVectors_holds p) (polyDifferenceFiniteDim_holds p) (bidegreeSpaceBasicProperties_holds p) (senFunctions_polynomialFunctionsSpan_holds p) (killsQuotientFunctions_holds₂ p)
  (w60_P3_of p hB hD)
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.Top

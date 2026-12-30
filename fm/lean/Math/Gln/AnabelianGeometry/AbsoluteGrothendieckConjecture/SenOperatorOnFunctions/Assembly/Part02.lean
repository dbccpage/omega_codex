import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.OrderOne.FirstOrder
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.OrderOne.Main
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem directionalLeibnizRule_holds₂ : DirectionalLeibnizRule p := SenLeibnizRule.directional_leibniz_rule_of p (SenOperatorExistence.ext_main p) (senFunctions_innerNilpotentAlgebraStep_holds p) (weightVectorIsEigenvector_holds p) (FiniteFunctionAlgebra.senOperatorEquivariance_holds p)
  (polyDifferenceFiniteDim_holds p) (frameExists_holds₂ p) (bidegreeSpaceBasicProperties_holds p)
theorem orderTwoFirstStep_holds : OrderTwoFirstStep p := OrderOneCase.orderTwoFirstStep_of_frameExists p (cubeQuotientHodgeTate_holds p) (directionalLeibnizRule_holds₂ p) (bidegreeSpaceBasicProperties_holds p) (polyDifferenceFiniteDim_holds p)
  (frameExists_holds₂ p) (senFunctions_innerNilpotentAlgebraStep_holds p) (weightVectorIsEigenvector_holds p) (killsQuotientFunctions_holds₂ p)
theorem allOrdersOfFirstOrder_holds : DerivativeOnTarget p := OrderOneCase.tgt_of p (orderTwoFirstStep_holds p) (killsQuotientFunctions_holds₂ p) (polyDifferenceFiniteDim_holds p) (senFunctions_innerNilpotentAlgebraStep_holds p) (weightVectorIsEigenvector_holds p)
  (FiniteFunctionAlgebra.senOperatorEquivariance_holds p) (SenOperatorExistence.ext_main p) (bidegreeSpaceBasicProperties_holds p)
theorem orderTwoSecondStep_holds : OrderTwoSecondStep p := orderTwoSecondStep_of_allOrdersOfFirstOrder p (SenOperatorExistence.ext_main p) (FiniteFunctionAlgebra.senOperatorEquivariance_holds p) (weightVectorIsEigenvector_holds p) (polyDifferenceFiniteDim_holds p)
  (freeOnDifferentials_holds₂ p) (bidegreeSpaceBasicProperties_holds p) (directionalLeibnizRule_holds₂ p) (allOrdersOfFirstOrder_holds p)
theorem w60_P1_of (hB : BoundStatement p) : P1_Cut p := top_p1_of p hB (levelGainExceedsBound_holds₂ p) (orderTwoFirstStep_holds p) (allOrdersOfFirstOrder_holds p)
theorem w60_P2_of (hB : BoundStatement p) (hD : DepthFourStatement p) : P2_Cut p :=
  top_p2_of p hB hD (levelGainExceedsBound_holds₂ p) (w60_P1_of p hB) (orderTwoSecondStep_holds p) (allOrdersOfFirstOrder_holds p)
theorem w60_P3_of (hB : BoundStatement p) (hD : DepthFourStatement p) : P3_Cut p :=
  top_p3_of p (w60_P1_of p hB) (w60_P2_of p hB hD) (directionalLeibnizRule_holds₂ p) (bidegreeSpaceBasicProperties_holds p)
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.Top

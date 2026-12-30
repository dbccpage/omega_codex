import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Norm.LatticeExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.InductionStep.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Spanning
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.InductionSteps.Norm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.InductionSteps.FirstAndSecondStep
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem st_small : HomSmallOnLevel p := U.nrm_small_of p (MagnusCoordinates.magnusExpansion_holds₂ p)
theorem functionNormBound_holds : FunctionNormBound p := st_nrm p (U.completedGroupAlgebraCoordinates_holds p)
theorem topBidegreeCoeffHom_holds : TopBidegreeCoeffHom p := U.step_top_of p (U.bidegreeSpanBasicFacts_holds p)
theorem levelGainExceedsBound_holds : LevelGainExceedsBound p :=
  U.step_of p (topBidegreeCoeffHom_holds p) (U.bidegreeSpanBasicFacts_holds p) (U.freeOnDifferentials_holds p) (functionNormBound_holds p) (st_small p) (U.poly_difference_finite_dim p)
theorem st_P1 : P1_Cut p := st_p1 p (levelGainExceedsBound_holds p)
theorem st_P2 : P2_Cut p := st_p2 p (levelGainExceedsBound_holds p)
theorem st_P3 : P3_Cut p := U.top_p3_of p (U.directionalLeibnizRule_holds p) (U.bidegreeSpanBasicFacts_holds p)

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps

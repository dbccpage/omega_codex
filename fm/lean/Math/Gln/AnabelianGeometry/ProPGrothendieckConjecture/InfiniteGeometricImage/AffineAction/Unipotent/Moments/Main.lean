import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Moments.SumOfExponents
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part03

noncomputable section
namespace ProPGrothendieck.SO.A.U
theorem movingWeightPlane_of_gaugeMinors (fs : StablePieceAtOne) (gd : DoubleWeightGoodPoint) (mg : GaugeMinorsStatement) : MovingWeightPlaneStatement :=
  sumOfExponents_of_hypotheses fs gd mg ProPGrothendieck.VirtuallySolubleAction.nodalCurveReduction_holds₇ P.cg_holds P.ba_holds₂ (P.l2_of ProPGrothendieck.VirtuallySolubleAction.nodalCurveReduction_holds₇) (P.in_of ProPGrothendieck.VirtuallySolubleAction.nodalCurveReduction_holds₇ (P.ev_of ProPGrothendieck.VirtuallySolubleAction.nodalCurveReduction_holds₇))
end ProPGrothendieck.SO.A.U

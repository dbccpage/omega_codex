import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Assembly
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.StepBound
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FiltrationExtension
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.TwistInvariance
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.TwistIndicator
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.LengthTriangle
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.Main
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.MergeDegreeInequality
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.CollisionAsSum
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.MergeIndexFinite
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.MergeStepReduction
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.MergeReductionL1
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.MergeReduction
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.SumMeetReduction
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.SumMeetLaw
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.Main
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.TwistLipschitz
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.DegreeSupermodular
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.IndexSummable
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Collision.Main
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Collision.RayLaw
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Collision.MergeInequality
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Collision.MergeNetworkSum
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Collision.Comparator
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Collision.CollisionOnMesh
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.Lengths.Main
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Main
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.Main

namespace AbcNumberFields.DegreeFree.Laws
open AbcNumberFields.DegreeFree.Layer

theorem boxLaw : BoxLaw :=
  Box.boxLaw_of
    (Box.boxLawSum_of
      (TwistB.mergeInequality_of TwistB.goodComparator (TwistB.networkSum_of TwistB.goodComparator) TwistB.colOnMesh)
      TwistA.degreeSupLe (Box.colEqSum_of TwistB.colOnMesh) (Box.colIndexFinite_of TwistB.goodComparator))
    (Box.redBoxLaw_of
      (Box.redBoxL1_of (Box.redBoxStep_of (Box.colIndexFinite_of TwistB.goodComparator))
        (Box.colEqSum_of TwistB.colOnMesh)))

theorem numberFieldModelLaws_holds : NumberFieldModelLaws :=
  numberFieldModelLaws_of_parts boxLaw (supInfLaw_of ⟨TwistA.degreeSupLe, TwistA.supDefSummable, Box.redSupInf⟩) stepBound
    extensionLaw twistInvariant twistLipschitz twistIndicator (TwistB.twistBoxLaw_of_boxLaw boxLaw)
    TwistA.twistSupermodular TwistA.twistWindow twistRay TwistB.twistCrossDefect LengthLaws₂.lengthBound lengthTriangle
    LengthLaws₂.lengthIndex CurveA.curveExistsLaw CurveA.curveHeightLaw CurveA.curveReductionLaw CurveB.curveGainLaw
    CurveB.curveStepLaw CurveB.curveLevelLaw

end AbcNumberFields.DegreeFree.Laws

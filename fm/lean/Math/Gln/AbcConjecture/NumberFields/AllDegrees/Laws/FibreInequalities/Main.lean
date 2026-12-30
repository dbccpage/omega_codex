import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.HeightAsSum
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.MultiplicationByVariable
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.TorsionStep
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.TorsionSum
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.ContactStep
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.ContactFibre
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.TaylorCoefficients
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.CongruentLevelStep
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.CurveStep
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.CongruentLevel
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.EvaluationKernelImage
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.EvaluationVolume
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.TorsionLowerBound
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.LinearFormDivision
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.IntegerPointStep
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.IntegerPointBound
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.SharpFibreHeight
import Gln.AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.Main

namespace AbcNumberFields.DegreeFree.Laws.CurveB

theorem torsionSumLaw : TorsionSum :=
  torsionSum (torsionStep (evalKernelImage CurveA.volumeBoundLaw) mulTBound) CurveA.sectionDegreeLaw heightAsSum

theorem curveGainLaw : CurveGain :=
  curveGain_of (pointEvalBound (stepLower (divisionBound CurveA.volumeBoundLaw) torsionLower)
    (evalVolume CurveA.volumeBoundLaw) heightAsSum) CurveA.sectionDegreeLaw

theorem curveStepLaw : CurveStep := curveStep_of torsionSumLaw (contactFibre contactStep)

theorem curveLevelLaw : CurveLevel := curveLevel_of torsionSumLaw (levelStep taylorStep)

end AbcNumberFields.DegreeFree.Laws.CurveB

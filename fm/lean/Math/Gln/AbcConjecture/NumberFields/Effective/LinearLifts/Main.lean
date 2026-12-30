import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.PolynomialLifts
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.HalfDistance
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.TestCurve
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.NormDefect
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.TwoNodes
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.LineLabels
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.ConsecutiveJets
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.PairSum
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.CurveNearLines
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.SlopeBound
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.IntervalPrimeBounds
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.HalvedLabels
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.ReducedFibre
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.HalvedCurveHeight
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.HalvedFibre
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.Doubling
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.LeastSizes
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.AllSizes
import Gln.AbcConjecture.NumberFields.Effective.LinearLifts.LinearExponent

namespace AbcNumberFields.E.LiftsS

open AbcNumberFields.E.LiftsP AbcNumberFields.Extra.Lifts

theorem allSizes : AllSizes := by
  have hBoxPeel : BoxPeel := boxPeel
  have hFresh : ExistsFresh := existsFresh
  have hDegreeOnePlacePrimes : PrimeNumbers := primeNumbers
  have hScaleProperty : ScaleNumbers := scaleNumbers
  have hPrefixOrder : PrefixOrder := prefixOrder_of prefixBox
  have hAboveCurve : AboveCurve := aboveCurve_of (curveLadder_of hBoxPeel curveJet curvePair) aboveShift
  have hStep : StateStep := stateStep_of existsNodes hDegreeOnePlacePrimes hScaleProperty hAboveCurve
  have hPeriodic : ExistsPeriodic := existsPeriodic_of hDegreeOnePlacePrimes hScaleProperty aboveStart hStep
  have hLiftMeet : LiftMeet := liftMeet_of hDegreeOnePlacePrimes hScaleProperty hFresh (meetNear_of hFresh)
  have hZero : RoundZero := roundZero_of hDegreeOnePlacePrimes hScaleProperty hPeriodic (ladderSource_of hBoxPeel) existsMeetRead hLiftMeet
    meetLeFree leMeet upperSelf
  have hShiftedSumNormUpperBound : ExistsUpper :=
    existsUpper_of cutDatumUpper hPrefixOrder (prefixCutDatum_of prefixBox hPrefixOrder) prefixMeet
  have hSucc : RoundSucc := roundSucc_of hDegreeOnePlacePrimes hScaleProperty (liftCut_of hDegreeOnePlacePrimes hScaleProperty hFresh projectionInBall) hLiftMeet
    existsCutRead cutOrder cutDatumLower hShiftedSumNormUpperBound leShiftTrans (sourceOfRead_of hFresh) existsMeetRead leMeet meetLeMeet
  have hSmall : SmallOfRound := smallOfRound_of hDegreeOnePlacePrimes hScaleProperty sandwich
  exact @allSizes_of hDegreeOnePlacePrimes hZero hSucc hSmall halfDistance testCurve twoNodes lines consecutive slopeBound roomAt
    halvedLabels reducedFibre normDefectOf pairSumOf trackingOf halvedCurveOf halvedFibreOf doublingOf leastSizesOf
    allSizesOf

theorem linearLifts : LinearLifts := @linearLiftsOf @allSizes

end AbcNumberFields.E.LiftsS

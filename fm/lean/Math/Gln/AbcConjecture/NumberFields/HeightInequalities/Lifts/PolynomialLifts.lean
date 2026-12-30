import Gln.AbcConjecture.NumberFields.Effective.PolynomialLifts.Main
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.NumbersAtPrimes
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.AdmissibleScaleNumbers
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.ExistsIndependentRenaming
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.ProjectionInBall
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.ShiftedOrderTransitive
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.UpperCutDatum
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.LowerCutDatum
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.ExistsCutReading
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.CutPreservesOrder
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.ReadingBetweenJets
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.DigitPrefixBox
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.PrefixOrder
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.DigitPrefixCutDatum
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.PrefixMeet
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.UpperFamilyFreeDigits
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.ExistsUpperFamily
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.ExistsMeetReading
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.MeetApproximation
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.PeriodicMeetBound
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.MeetLowerBound
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.MeetUpperBound
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.SourceOfReading
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.FreeFiltrationLowerBound
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.BoxSumSummand
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.CurveJet
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.CurvePair
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.CurveLadder
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.AboveShift
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.AboveCurve
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.LadderSource
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.ExistsNodes
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.RationalIterationStep
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.ExistsPeriodic
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.LiftMeet
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.CutOfLiftedReadings
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.IterationRoundZero
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.IterationRoundSucc
import Gln.AbcConjecture.NumberFields.HeightInequalities.Lifts.SmallLiftsOfRounds

namespace AbcNumberFields.Extra.Lifts

open AbcNumberFields.E.LiftsP

theorem polyLifts : PolyLifts := by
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
  have hShiftedSumNormUpperBound : ExistsUpper := existsUpper_of cutDatumUpper hPrefixOrder (prefixCutDatum_of prefixBox hPrefixOrder) prefixMeet
  have hSucc : RoundSucc := roundSucc_of hDegreeOnePlacePrimes hScaleProperty (liftCut_of hDegreeOnePlacePrimes hScaleProperty hFresh projectionInBall) hLiftMeet
    existsCutRead cutOrder cutDatumLower hShiftedSumNormUpperBound leShiftTrans (sourceOfRead_of hFresh) existsMeetRead leMeet meetLeMeet
  have hSmall : SmallOfRound := smallOfRound_of hDegreeOnePlacePrimes hScaleProperty sandwich
  exact @polyLifts_of hDegreeOnePlacePrimes hZero hSucc hSmall

end AbcNumberFields.Extra.Lifts

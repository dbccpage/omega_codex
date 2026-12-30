import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Assembly
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.MostPairs
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.NormsAndHouses
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.TransferToPairs
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.GramBounds
import Gln.AbcConjecture.NumberFields.AllDegrees.Slope.ExactPoints
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.RepresentativeMoves
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.ExactConfigurations
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.ApproximateBox
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.RepresentativeMetric
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.RepresentativeSum
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.FibreReduction
import Gln.AbcConjecture.NumberFields.AllDegrees.Slope.FibreRepresentative
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.ShapedFiltrations
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.SpreadDoubling
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.SymmetricDoubling
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.SymmetricSlopeBound
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.BusemannConcavity
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.RepresentativeDirectSum
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.HalfPointDistance
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.HalvingTreeBounds
import Gln.AbcConjecture.NumberFields.AllDegrees.SingleScale.PairsAboveLevel
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.Rounding
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.Basic
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.Sum
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.SharpFibre
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.RowRemoval
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.ShearedVariables
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Parameters.SpanningBasis
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Frames.OrderWeights
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Frames.AdaptedRows
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Shears.RowExchange
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Frames.PlaneExactPoints
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Moves.ShortIntegerVectors
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.ShearCurve
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Parameters.AuxiliaryPrime
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.UpperBounds.TwistedHeightToHeight
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.FreeFibre
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.OrderExchange
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Shears.SharpLifts
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.OrderLowering
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.IntegerDoubling
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.IntegerAllSizes
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.Tree
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.FlagDerivativeRemoval
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.Descent
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.BoundedFiltrations
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.Moves
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Frames.Rows
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.SubfamilyExtension
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.TwoPointFrames
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Moves.BoxMoves
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.Distances
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Moves.VariableFamilies
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.Canonical
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.TranslateCurve
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Shears.PrimePowerShear
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.IndependentCopy
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.DyadicSums
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.UpperBounds.FiltrationRay
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Words.IndexBound
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Scales.LevelCombinatorics
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Shears.UnitriangularOnFrame
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Frames.GramNorms
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Frames.GramIncrement
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Parameters.ReferenceData
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Parameters.GoodPrimeExistence
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Moves.UnitriangularProduct
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.AuxiliaryPrimeLattice
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.FrameIndependence
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.ReferenceLatticeIncrement
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.SlopeFunction
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.LatticeSemistability
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.LatticeIncrement
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.SmallIntegerPoints
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.SlabPointRay
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.SlabPointShear
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.BasePoint.AdmissibleMoves
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Words.StabiliserFixed
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.HeightLowerBound
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.TightStep
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.ExistenceForAllWeights
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Words.StepReduction
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Words.TrackedSumsAndMeets
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Words.TrackedLatticeWords
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Words.MovedSteps
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Words.ShapedLatticeWords
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.UpperBounds.SlabPoint
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.Corners
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Words.TwistedDegreeBound
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Words.AtomTightness
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Words.DepthOneCongruence
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Words.Liouville
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Words.Reduction
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Scales.TemplateShape
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Representatives.Numerators
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.SlopeLaws.AtBasePoint
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Frames.Frame
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.SlopeLaws.StandardScale
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Parameters.Existence
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Scales.AdmissibleLiftSizes
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Parameters.ScaleChain
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.UnitInequalities
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.BaseIntegerLifts
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Parameters.RemovalBounds
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Parameters.ScaleInequalities
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Lifts.OneVariable

namespace AbcNumberFields.DegreeFree.Layer.Bounded

theorem pairIntervalFacts_holds : PairIntervalFacts where
  pairCountingLawsOf := pairCountingLawsOf_holds
  houseFacts := houseFactsOf
  transfer := transferOf
  gramBounds := gramBoundsOf
  exactPointLawsOf := exactPointLawsOf_holds
  representativeMoveLawsOf := representativeMoveLawsOf_holds
  boxFacts := boxFactsOf
  scaleBox := scaleBoxOf
  repMetric := repMetricOf
  repSum := repSumOf
  fibreRed := fibreRedOf
  fibreRep := fibreRepOf
  shapedFiltrationLawsOf := shapedFiltrationLawsOf_holds
  spreadDouble := spreadDoubleOf
  symDouble := symDoubleOf
  slopeTop := slopeTopOf
  midpoint := midpointOf
  repBlock := repBlockOf
  halfLabels := halfLabelsOf
  leafBounds := leafBoundsOf
  windowExists := windowExistsOf

theorem stages : Stages where
  finish := finishOf
  liftBasic := liftBasicOf
  liftSum := liftSumOf
  liftSharp := liftSharpOf
  liftRemove := liftRemoveOf
  liftPush := liftPushOf
  existsSpanning := existsSpanningOf
  orderFacts := orderFactsOf
  adaptAt := adaptAtOf
  swapAt := swapAtOf
  planeExactPointsOf₂ := planeExactPointsOf_holds
  movesOf := movesOfOf
  fullCurve := fullCurveOf
  auxPrime := auxPrimeOf
  untwist := untwistOf
  liftSpread := liftSpreadOf
  liftGain := liftGainOf
  sharpBasic := sharpBasicOf
  liftLower := liftLowerOf
  intDouble := intDoubleOf
  intAll := intAllOf
  liftBuild := liftBuildOf
  liftStrip := liftStripOf
  liftDescend := liftDescendOf
  mildClosure := mildClosureOf_holds
  standardRepLaws₂ := stdRepMovesOf_holds
  rowFacts := rowFactsOf
  stdRepExtension := rpExtOf
  stdRepFrame := rpFrameOf
  boxMoves := boxMovesOf
  rpDist := rpDistOf
  moveComposition₂ := moveCompositionOf_holds
  hasK := hasKOf
  translateCurveRep := curveRpOf
  stepMove := stepMoveOf
  stdRepDoubling := rpDoubleOf
  copies := copiesOf
  upperBound := upperBoundOf
  indexBound := indexBoundOf
  rungCombinatoricsOf₂ := rungFactsOf
  shearFacts := shearFactsOf
  gramFacts := gramFactsOf
  gramGain := gramGainOf
  referenceRepExists := refExistsOf
  goodExists := goodExistsOf
  ladderMove := ladderMoveOf
  latticeFacts := latticeFactsOf
  anchorFree := anchorFreeOf
  mergeBound := mergeBoundOf
  anchorSlope := anchorSlopeOf
  anchorTop := anchorTopOf
  anchorGain := anchorGainOf
  anchorSmall := anchorSmallOf
  anchorRay := anchorRayOf
  anchorShear := anchorShearOf
  anchorMoves := anchorMovesOf
  fixFacts := fixFactsOf
  heightLower := heightLowerOf
  tightLevel := tightLevelOf
  valsExist := valsExistOf
  trackStep := trackStepOf
  trackOps := trackOpsOf
  trackWords := trackWordsOf
  trackVal := trackValOf
  wordShaped := wordShapedOf
  slabUpperBound := slabUpperOf
  corner := cornerOf
  wordTop := wordTopOf
  atomTight := atomTightOf
  congruence := congruenceOf
  liouville := liouvilleOf
  reduction := reductionOf
  templateShape := templateShapeOf
  numerators := numeratorsOf
  templateSlopeLaws := templateSlopeLawsOf_holds
  frameFacts := frameFactsOf
  slopeLawsAtStdScale := slopeLawsAtStdScaleOf_holds
  paramsExist := paramsExistOf
  sizeInequalities := sizeInequalitiesOf_holds
  preBounds := preBoundsOf
  liftUnits := liftUnitsOf
  baseLifts := baseLiftsOf
  removalFits := removalFitsOf
  unitInequalities := ctxNumsOf
  contextLifts := ctxLiftsOf

end AbcNumberFields.DegreeFree.Layer.Bounded

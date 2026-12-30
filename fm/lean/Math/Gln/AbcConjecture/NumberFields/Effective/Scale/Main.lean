import Gln.AbcConjecture.NumberFields.Effective.Scale.Assembly
import Gln.AbcConjecture.NumberFields.Effective.Scale.Lemmas
import Gln.AbcConjecture.NumberFields.LiouvilleRule.Model
import Gln.AbcConjecture.NumberFields.Effective.Scale.ChainOfScales
import Gln.AbcConjecture.NumberFields.Effective.Scale.UnitInequalities
import Gln.AbcConjecture.NumberFields.Effective.Scale.CanonicalRepresentatives
import Gln.AbcConjecture.NumberFields.Effective.Scale.LevelStep
import Gln.AbcConjecture.NumberFields.Effective.Scale.CongruentLevel
import Gln.AbcConjecture.NumberFields.Effective.Scale.BoundedFiltrations
import Gln.AbcConjecture.NumberFields.Effective.Scale.RepresentativeMoves
import Gln.AbcConjecture.NumberFields.Effective.Scale.FamiliesOfExactConfigurations
import Gln.AbcConjecture.NumberFields.Effective.Scale.RepresentativeDistance
import Gln.AbcConjecture.NumberFields.Effective.Scale.ShearMove
import Gln.AbcConjecture.NumberFields.Effective.Scale.RepresentativeShear
import Gln.AbcConjecture.NumberFields.Effective.Scale.RepresentativeFrame
import Gln.AbcConjecture.NumberFields.Effective.Scale.FamilyMoves
import Gln.AbcConjecture.NumberFields.Effective.Scale.StepMove
import Gln.AbcConjecture.NumberFields.Effective.Scale.UpperBound
import Gln.AbcConjecture.NumberFields.Effective.Scale.IndexBound
import Gln.AbcConjecture.NumberFields.Effective.Scale.LevelCombinatorics
import Gln.AbcConjecture.NumberFields.Effective.Scale.ShearsOnFrame
import Gln.AbcConjecture.NumberFields.Effective.Scale.GramNorms
import Gln.AbcConjecture.NumberFields.Effective.Scale.GramFrameWeightsExtensionByZero
import Gln.AbcConjecture.NumberFields.Effective.Scale.ReferenceDataExists
import Gln.AbcConjecture.NumberFields.Effective.Scale.GoodPrimeExists
import Gln.AbcConjecture.NumberFields.Effective.Scale.TriangularSubstitutionProduct
import Gln.AbcConjecture.NumberFields.Effective.Scale.LatticeAtAuxiliaryPrime
import Gln.AbcConjecture.NumberFields.Effective.Scale.AuxiliaryLatticeIndependence
import Gln.AbcConjecture.NumberFields.Effective.Scale.AuxiliaryLatticeSlope
import Gln.AbcConjecture.NumberFields.Effective.Scale.AuxiliaryLatticeSemistability
import Gln.AbcConjecture.NumberFields.Effective.Scale.AuxiliaryLatticeLowerBound
import Gln.AbcConjecture.NumberFields.Effective.Scale.SmallIntegerPoints
import Gln.AbcConjecture.NumberFields.Effective.Scale.SlabPointOnRay
import Gln.AbcConjecture.NumberFields.Effective.Scale.AuxiliaryLatticeShear
import Gln.AbcConjecture.NumberFields.Effective.Scale.AdmissiblePointTranslations
import Gln.AbcConjecture.NumberFields.Effective.Scale.ShapedMove
import Gln.AbcConjecture.NumberFields.Effective.Scale.Frame
import Gln.AbcConjecture.NumberFields.Effective.Scale.StabiliserFixesSteps
import Gln.AbcConjecture.NumberFields.Effective.Scale.HeightLowerBound
import Gln.AbcConjecture.NumberFields.Effective.Scale.TightLevel
import Gln.AbcConjecture.NumberFields.Effective.Scale.RepresentativesExist
import Gln.AbcConjecture.NumberFields.Effective.Scale.TrackedSteps
import Gln.AbcConjecture.NumberFields.Effective.Scale.TrackedSumsMeets
import Gln.AbcConjecture.NumberFields.Effective.Scale.TrackedWords
import Gln.AbcConjecture.NumberFields.Effective.Scale.TrackedMovedSteps
import Gln.AbcConjecture.NumberFields.Effective.Scale.WordShaped
import Gln.AbcConjecture.NumberFields.Effective.Scale.SlabUpperBound
import Gln.AbcConjecture.NumberFields.Effective.Scale.Corner
import Gln.AbcConjecture.NumberFields.Effective.Scale.WordTwistedDegree
import Gln.AbcConjecture.NumberFields.Effective.Scale.AtomTight
import Gln.AbcConjecture.NumberFields.Effective.Scale.Congruence
import Gln.AbcConjecture.NumberFields.Effective.Scale.Liouville
import Gln.AbcConjecture.NumberFields.Effective.Scale.Reduction
import Gln.AbcConjecture.NumberFields.Effective.Scale.TemplateShape
import Gln.AbcConjecture.NumberFields.Effective.Scale.Numerators
import Gln.AbcConjecture.NumberFields.Effective.Scale.TemplateSlopeLaws
import Gln.AbcConjecture.NumberFields.Effective.Scale.SlopeLawsStandardScale
import Gln.AbcConjecture.NumberFields.Effective.Scale.VariableSizes
import Gln.AbcConjecture.NumberFields.Effective.Scale.ThresholdBounds

namespace AbcNumberFields.E.Scale

theorem stages : Stages where
  preBounds := preBoundsOf
  numsOfPre := numsOfPreOf
  hasKOfPre := hasKOfPreOf
  hasStepOfPre := hasStepOfPreOf
  hasConOfPre := hasConOfPreOf
  mildClosure := mildClosureOf_holds₂
  standardRepLaws₂ := stdRepMovesOf_holds₂
  famOfMove := famOfMoveOf
  rpDist := rpDistOf
  shearMove := shearMoveOf
  shearInvariance := rpShearOf
  stdRepFrame := rpFrameOf
  moveComposition₂ := moveCompositionOf_holds₂
  stepMove := stepMoveOf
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
  anchorSlope := anchorSlopeOf
  anchorTop := anchorTopOf
  anchorGain := anchorGainOf
  anchorSmall := anchorSmallOf
  anchorRay := anchorRayOf
  anchorShear := anchorShearOf
  anchorMoves := anchorMovesOf
  shapedMove := shapedMoveOf
  frameFacts := frameFactsOf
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
  templateSlopeLaws := templateSlopeLawsOf_holds₂
  slopeLawsAtStdScale := slopeLawsAtStdScaleOf_holds₂
  sizeInequalities := sizeInequalitiesOf_holds₂
  threshold_condition_stage := thresholdConditionReduction_holds

theorem slopeLawsWith_holds : MachineQ.WordSlopeLawsWith preF := slopeLawsWith_of_stages G.modelExists scalePrerequisites_holds stages

theorem length_rule_mod_prime_preF : PreQ preF := MachineQ.length_rule_mod_prime_of_slope_laws preF slopeLawsWith_holds

end AbcNumberFields.E.Scale

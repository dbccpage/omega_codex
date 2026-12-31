import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.RemovalAssembly
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.CodeFrame
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.RandomMultiplier
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.IntegerBallCount
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.DualClassCount
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.IdealPointsInBox
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.NearClassCount
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.MultiplierLine
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.DualHouseLowerBound
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.CommonDenominator
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.FiniteDigits
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.InfiniteDigits
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.KernelCovering
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.NumberSystem
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.WeightedNorms
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.NumberSystemExtension
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.ValueLift
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.KernelGenerators
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.DifferentRelation
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.TraceDualOfGoodBasis
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.DifferentRelationJet
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.WeightedPolynomialSize
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.JetConductor
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.MaximalGenerators
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.LocalGenerators
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.PowerOfRelations
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.SymbolLift
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.JetApproximation
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.JetLift
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.CyclicDifferential
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.ExistsNormalForm
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.InverseCoordinates
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.CurveParameter
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.SmallRepresentatives
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.MonomialCoordinates
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.JetLeadingCoordinate
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.ExponentOrder
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.PolynomialFlag
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.FlagPolarisation
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.ExistsPresentation
import Gln.AbcConjecture.NumberFields.RootDiscriminantBound.Presentations.RemovalData

namespace AbcNumberFields.DegreeFree

theorem removalStages : RemovalStages where
  code := codeFrame
  multiplier := randomMultiplierCut integerBallCount_holds dualClassCount idealBoxCount_holds nearClassCount (multiplierLineOf dualHouseLower_holds)
  denominator := commonDenominator_holds
  finite := finiteDigits_holds
  infinite := infiniteDigits_holds
  kernel := kernelCovering_holds
  system := numberSystemOf
  norms := normFacts_holds
  extend := systemExtend_holds
  value := valueLift_holds
  generators := kernelGeneratorsOf_holds
  different := differentRelationOfCut traceDualOfGoodBasis_holds differentRelationJet_holds polyLeArith_holds
  conductor := jetConductor_holds
  maximal := maximalGenerators_holds
  localGenerators := localGeneratorsOf
  power := powerOfRelationsOf
  symbol := symbolLiftOf_holds
  nearSection := nearSectionOf
  jet := jetLiftOf_holds
  cyclic := cyclicDifferential_holds
  normal := existsNormalForm_holds
  inverse := inverseCoordinates
  parameter := curveParameter_holds
  small := smallRepresentativesOf
  monomial := monomialCoordinates
  shift := shiftJetOf_holds
  order := orderFacts_holds
  flag := existsPolyFlagOf
  polarise := polarise_holds
  presentation := existsPresentationOf_holds
  data := removalDataOf_holds

theorem existsRemovalData : ExistsRemovalData := existsRemovalData_of removalStages

end AbcNumberFields.DegreeFree

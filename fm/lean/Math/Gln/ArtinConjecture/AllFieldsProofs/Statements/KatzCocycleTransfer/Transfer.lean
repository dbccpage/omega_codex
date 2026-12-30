import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.SubfieldCoordinates
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.WittMeasurePushforward
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.LatticePairConfiguration
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.HermitianMetric
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.UnitActionInCoordinates
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.GaussThetaCocycleInCoordinates
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.GaussThetaIntegralAdditivity
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.BoxDecomposition
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.BoxFourierTransform
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.MonomialExpansion
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzCocycleTransfer.VolumeConstantIntegral
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.Z.X

def HeadTransfer : Prop :=
  HeadFacts → HeadBases → HeadPt → HeadDistPush → HeadCfg → HeadMetricE → HeadConvMove → GaussThetaCocycleInCoordinates → HeadGaussLinE →
    HeadBoxes → FourierTransformOfBoxes → HeadPolyExp → HeadUnit → HeadCocycle1

end ArtinAllFieldsProofs.Z.X

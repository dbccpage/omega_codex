import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.FirstComposition
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam.FirstCompositionValuations
open ArtinGalois.Fam ArtinGalois.Fam.FamilyFirstComposition

def InertHeckeValuationImplication : Prop := ∀ [CanP], AutomorphicInputs → ArtinGalois.Fam.DescentsExistUnique.WtPsi → InHecke2 → CoefficientRingProperties → WeightRingProperties → AxisWeightMapUnique → InertHeckePolyShape
def InductionStepOfAxisWeightMap : Prop := AxisWeightMapUnique → InductionStepImplication

def J1 : Prop :=
  FamilyThroughAnchorImplication → RecognitionImplication → ArtinGalois.FA.UnramifiedExtensionNormality → ArtinGalois.FA.F_degree → N_F8_0 → TraceRationalImplication → FamilyTraceImplication → N_F8_2a →
  ArtinGalois.Fam.F8_cen.N_Frob → N_F8_2b → PolarizationConclusion →
  LevelIndependenceImplication → FamilyBaseChangeImplication → ChangeOfDatumImplication → GermAtOriginImplication →
  FamilyRationalityImplication → SecondAxisImplication → HeckePolysInterpolateImplication → InertHeckeValuationImplication → FamilyAlmostEverywhereImplication → FamilyLocalImplication → AxisCharacterImplication → FamilyAxisImplication →
  AxisGaloisImplication → AxisOpenLocusConclusion →
  InductionBaseImplication → InductionStepOfAxisWeightMap → N_F13_1 → Out1
end ArtinGalois.Fam.FirstCompositionValuations

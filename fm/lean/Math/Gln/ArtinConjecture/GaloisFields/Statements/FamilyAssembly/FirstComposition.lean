import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Main
import Gln.ArtinConjecture.GaloisFields.Statements.Families.CentralCharacter
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam.FamilyFirstComposition
open ArtinGalois.Fam

def PolarizationConclusion : Prop := ∀ [CanP], Up → AutomorphicInputs → FamilyThroughAnchorTheorems → BaseChangeTowerProperties → ArtinGalois.Fam.F8_cen.Frob → FamilyPolarisationStatement
def AxisOpenLocusConclusion : Prop := ∀ [CanP], Up → AutomorphicInputs → WeightRingProperties → FamilyThroughAnchorTheorems → BaseChangeTowerProperties → InertPrimeNonzeroTrace → FamilyAxisTheorem → AxisOpenLocus

def J1 : Prop :=
  FamilyThroughAnchorImplication → RecognitionImplication → ArtinGalois.FA.UnramifiedExtensionNormality → ArtinGalois.FA.F_degree → N_F8_0 → TraceRationalImplication → FamilyTraceImplication → N_F8_2a →
  ArtinGalois.Fam.F8_cen.N_Frob → N_F8_2b → PolarizationConclusion →
  LevelIndependenceImplication → FamilyBaseChangeImplication → ChangeOfDatumImplication → GermAtOriginImplication →
  FamilyRationalityImplication → SecondAxisImplication → HeckePolysInterpolateImplication → InertHeckePolyShapeImplication → FamilyAlmostEverywhereImplication → FamilyLocalImplication → AxisCharacterImplication → FamilyAxisImplication →
  AxisGaloisImplication → AxisOpenLocusConclusion →
  InductionBaseImplication → InductionStepImplication → N_F13_1 → Out1

def GaloisSideFrobeniusConclusion : Prop := FamilyThroughAnchorImplication → ArtinGalois.Fam.F8_cen.N_Frob →
  ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems ∧ ArtinGalois.Fam.F8_cen.Frob
end ArtinGalois.Fam.FamilyFirstComposition

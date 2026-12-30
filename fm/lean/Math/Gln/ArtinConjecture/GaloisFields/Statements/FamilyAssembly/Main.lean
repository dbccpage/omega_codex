import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.ZetaFamilies.Statement
set_option autoImplicit false
namespace ArtinGalois.Fam
def AutomorphicInputsOfLocalLanglands : Prop := LocalCorrespondence.LLC → ArtinGalois.CuspidalCohomologyInputs.L1b → L3a → L3b → ArtinGalois.RCt.A2i → ArtinGalois.RCt.ParDAll → AutomorphicInputs
structure ComplexFreeFamilyTheorems : Prop where
  coefficientRingProperties₂ : CoefficientRingProperties
  weightRingProperties₂ : WeightRingProperties
  dense : FinOrderCharsZariskiDense
  heckeBaseChangeHom₂ : HeckeBaseChangeHom
  tower : BaseChangeTowerProperties
  form : ToralBaseChangeIsForm
  l7s : L7s
  l7a : L7a
  l7b : L7b
  l7c : L7c
  l8a : L8a
  l8b : L8b
  f10_0 : AxisWeightMapUnique
  f10_2 : AxisGaloisImageOpen
  desc : DescentsExistUnique
  dform : DescentsToralLevelZero
  wt : DescentsExistUnique.WtPsi
  anc : TwistedFormsAreAnchors
  f13_0 : DescendedOldformExists
  seed : SeedIsBaseChange
def Out0 : Prop := ∀ [CanP], AutomorphicInputs → ComplexFreeFamilyTheorems
structure AnchorRecognitionFamilyTheorems [CanP] : Prop where
  fake : FamilyThroughAnchorTheorems
  recognition : ApiRec
  f8_0 : UltrapowerFamilyRingProperties
  f8_1 : ScalarOperatorValueTheorem
  f8_2a : BlockPolynomialsStatement
  f8_2b : CentralCharacterStatement
  f8_2c : FamilyPolarisationStatement
  f9_lev : FamilyLevelIndependence
  f9_1 : FamilyBaseChangeTheorem
  f9_2a : FamilyChangeOfDatum
  f9_2b : FamilyGermAtOrigin
  f10_4 : AxisCharacterTheorem
  f10_1 : FamilyAxisTheorem
  f10_3 : AxisOpenLocus
  f13_1 : SolubleDescentTheorem
def Out1 : Prop := ∀ [CanP], Up → AutomorphicInputs → ComplexFreeFamilyTheorems → AnchorRecognitionFamilyTheorems
structure BaseChangeDescentFamilyTheorems [CanP] : Prop where
  f11_1 : HidaFamilyLimitTheorem
  slice : SliceBasicProperties
  f11_2a : SliceCompleteLocal
  f11_2b : SliceExistenceAndDensity
  f12_0 : CyclicGeneratorAction
  f12_1a : ComponentAnchorEtale
  cyclicDescentOfFixedComponent : FixedComponentCyclicDescent
  f12_3 : FamilyComparisonProposition
def Out2 : Prop := ∀ [CanP], Up → AutomorphicInputs → ComplexFreeFamilyTheorems → AnchorRecognitionFamilyTheorems → BaseChangeDescentFamilyTheorems
def Out3 : Prop := ∀ [CanP], Up → AutomorphicInputs → ComplexFreeFamilyTheorems → AnchorRecognitionFamilyTheorems → BaseChangeDescentFamilyTheorems → ZetaFamiliesTheorem
end ArtinGalois.Fam

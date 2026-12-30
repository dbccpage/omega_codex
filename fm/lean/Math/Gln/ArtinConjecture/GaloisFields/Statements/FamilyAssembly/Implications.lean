import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.Families.SliceRings.Statements
import Gln.ArtinConjecture.GaloisFields.Families.CyclicExtension.Statements
import Gln.ArtinConjecture.GaloisFields.Algebra.TwistedTrace.DerivationStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
set_option genInjectivity false
set_option genSizeOf false
variable {B : Base} {D : Datum B} {c : Coef B}

def CoefficientRingImplication : Prop := ∀ [CanP], CoefficientRingProperties
def WeightRingImplication : Prop := ∀ [CanP], CoefficientRingProperties → WeightRingProperties
def DensityImplication : Prop := ∀ [CanP], CoefficientRingProperties → FinOrderCharsZariskiDense
def FamilyThroughAnchorImplication : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems
def RecognitionImplication : Prop := ∀ [CanP], Up → WeightRingProperties → FamilyThroughAnchorTheorems → ApiRec
def TowerImplication : Prop := ∀ [CanP], AutomorphicInputs → BaseChangeTowerProperties
def FormImplication : Prop := ∀ [CanP], AutomorphicInputs → WeightRingProperties → BaseChangeTowerProperties → ToralBaseChangeIsForm
def HeckeBaseChangeImplication : Prop := ∀ [CanP], CoefficientRingProperties → WeightRingProperties → HeckeBaseChangeHom
def CyclicBaseChangeImplication : Prop := ∀ [CanP], InTw → StrongMultiplicityOneHypothesis → ArtinGalois.CuspidalCohomologyInputs.L1b → CyclicBaseChangeHypothesis ∧ BaseChangeIsobaricSum
def N_InRat : Prop := ArtinGalois.RCt.A2i → ArtinGalois.RCt.ParDAll → ArtinGalois.CuspidalCohomologyInputs.L1b → StrongMultiplicityOneHypothesis → InRat
def EisensteinLocusFirstImplication : Prop := ∀ [CanP], CoefficientRingProperties → WeightRingProperties → Null_ex → L7s ∧ L7a
def EisensteinLocusSecondImplication : Prop := ∀ [CanP], L7b
def EisensteinLocusThirdImplication : Prop := ∀ [CanP], CoefficientRingProperties → WeightRingProperties → StrongMultiplicityOneHypothesis → ExistsEisensteinPolynomial → Null_ex → L7c
def EisensteinLocusFourthImplication : Prop := ∀ [CanP], InHecke2 → StrongMultiplicityOneHypothesis → Null_ex → L8a
def EisensteinLocusFifthImplication : Prop := ∀ [CanP], CoefficientRingProperties → WeightRingProperties → ExistsEisensteinPolynomial → Null_ex → AxisWeightMapUnique → AxisGaloisImageOpen → L8b
def N_F8_0 : Prop := ∀ [CanP], Up → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → ArtinGalois.FA.UnramifiedExtensionNormality → UltrapowerFamilyRingProperties
def TraceRationalImplication : Prop := ∀ [CanP], Up → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → UltrapowerFamilyRingProperties → TraceRationalFunction
def FamilyTraceImplication : Prop := ∀ [CanP], Up → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → UltrapowerFamilyRingProperties → TraceRationalFunction → ScalarOperatorValueTheorem
def N_F8_2a : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → UltrapowerFamilyRingProperties → ScalarOperatorValueTheorem → BlockPolynomialsStatement
def N_F8_2b : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → CentralCharacterStatement
def PolarizationImplication : Prop := ∀ [CanP], Up → AutomorphicInputs → FamilyThroughAnchorTheorems → BaseChangeTowerProperties → FamilyPolarisationStatement
def LevelIndependenceImplication : Prop := ∀ [CanP], Up → WeightRingProperties → FamilyThroughAnchorTheorems → ApiRec → FamilyLevelIndependence
def FamilyBaseChangeImplication : Prop := ∀ [CanP], Up → AutomorphicInputs → WeightRingProperties → FamilyThroughAnchorTheorems → ApiRec → BaseChangeTowerProperties → ToralBaseChangeIsForm → HeckeBaseChangeHom → FamilyLevelIndependence → FamilyBaseChangeTheorem
def ChangeOfDatumImplication : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → ArtinGalois.FA.F_degree → FamilyLevelIndependence → FamilyBaseChangeTheorem → FamilyChangeOfDatum
def GermAtOriginImplication : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → ApiRec → FamilyLevelIndependence → FamilyGermAtOrigin
def AxisWeightMapImplication : Prop := ∀ [CanP], LocalCorrespondence.LLC → WeightRingProperties → AxisWeightMapUnique
def AxisGaloisImageImplication : Prop := ∀ [CanP], CoefficientRingProperties → AxisWeightMapUnique → AxisGaloisImageOpen
def FamilyDescentImplication : Prop := ∀ [CanP], AutomorphicInputs → BaseChangeTowerProperties → AxisWeightMapUnique → DescentsExistUnique
def FamilyFormImplication : Prop := ∀ [CanP], AutomorphicInputs → BaseChangeTowerProperties → AxisWeightMapUnique → DescentsExistUnique → DescentsToralLevelZero
def FamilyRationalityImplication : Prop := ∀ [CanP], AutomorphicInputs → DescentsExistUnique → DescentsToralLevelZero → DescentRationality
def SecondAxisImplication : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → ApiRec → AxisWeightMapUnique → L8a → DescentsExistUnique → DescentsToralLevelZero → CharFieldExtFamilyAxis
def HeckePolysInterpolateImplication : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → AxisWeightMapUnique → L7b → L8a → FamilyBaseChangeTheorem → DescentsExistUnique → DescentsToralLevelZero →
  CharFieldExtFamilyAxis → HeckePolysInterpolate
def InertHeckePolyShapeImplication : Prop := ∀ [CanP], InHecke2 → CoefficientRingProperties → WeightRingProperties → AxisWeightMapUnique → InertHeckePolyShape
def FamilyAlmostEverywhereImplication : Prop := ∀ [CanP], CoefficientRingProperties → AxisWeightMapUnique → DescentsExistUnique → DescentRationality → HeckePolysInterpolate → InertHeckePolyShape → DescentMatchAlmostAll
def FamilyLocalImplication : Prop := ∀ [CanP], AutomorphicInputs → WeightRingProperties → AxisWeightMapUnique → DescentsExistUnique → DescentsToralLevelZero → DescentLocalParameters
def AxisCharacterImplication : Prop := ∀ [CanP], WeightRingProperties → AxisWeightMapUnique → DescentsExistUnique → DescentMatchAlmostAll → DescentLocalParameters → AxisCharacterTheorem
def AnchorImplication : Prop := ∀ [CanP], AutomorphicInputs → WeightRingProperties → AxisWeightMapUnique → L8a → DescentsExistUnique → DescentsToralLevelZero → TwistedFormsAreAnchors
def FamilyAxisImplication : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → ApiRec → AxisWeightMapUnique → AxisCharacterTheorem → DescentsToralLevelZero → TwistedFormsAreAnchors → BlockPolynomialsStatement → CentralCharacterStatement → FamilyAxisTheorem
def AxisGaloisImplication : Prop := ∀ [CanP], AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → AxisWeightMapUnique → AxisGaloisImageOpen → InertPrimeNonzeroTrace
def AxisOpenLocusImplication : Prop := ∀ [CanP], Up → AutomorphicInputs → WeightRingProperties → FamilyThroughAnchorTheorems → BaseChangeTowerProperties → InertPrimeNonzeroTrace → AxisOpenLocus
def N_F13_0 : Prop := ∀ [CanP], AutomorphicInputs → WeightRingProperties → BaseChangeTowerProperties → AxisWeightMapUnique → DescentsExistUnique → DescentsToralLevelZero → TwistedFormsAreAnchors → DescendedOldformExists
def InductionBaseImplication : Prop := ∀ [CanP], Up → AutomorphicInputs → WeightRingProperties → FamilyThroughAnchorTheorems → ApiRec → FamilyLevelIndependence → FamilyGermAtOrigin → FamilyAxisTheorem → DescentsExistUnique → TwistedFormsAreAnchors → FamilyInductionBase
def InductionStepImplication : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → BaseChangeTowerProperties → HeckeBaseChangeHom → DescentsExistUnique → DescentsToralLevelZero → DescendedOldformExists → FamilyInductionStep
def N_F13_1 : Prop := ∀ [CanP], FamilyInductionBase → FamilyInductionStep → SolubleDescentTheorem
def N_F11_1 : Prop := ∀ [CanP], Up → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → ArtinGalois.FA.CharpolyRootsAtPoint → ArtinGalois.FA.NormalDomainTensorNormal → HidaFamilyLimitTheorem
def SliceImplication : Prop := ∀ [CanP], Up → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → UltrapowerFamilyRingProperties → AxisWeightMapUnique → SliceBasicProperties
def N_F11_2a : Prop := ∀ [CanP], Up → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → UltrapowerFamilyRingProperties → AxisWeightMapUnique → SliceCompleteLocal
def N_F11_2b : Prop := ∀ [CanP], Up → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → UltrapowerFamilyRingProperties → AxisWeightMapUnique → SliceExistenceAndDensity
def InvariantCyclicDescent : Prop := ∀ (B : Base) (D D' : Datum B) (A : F0 D) (A' : F0 D') (k : ℕ) (Y : Cyc A A' (B.p ^ k)),
  (∀ φ' : RamanujanSelberg.G D'.K D'.N → ℂ, IsAlmostSphericalCuspForm φ' → IsInv φ' → IsGaloisConjugateForm Y.γ φ' φ' → ∃ φ : RamanujanSelberg.G D.K D.N → ℂ, IsInv φ ∧ IsCuspidalBaseChange₃ φ φ') ∧
  ∀ (φ₁ φ₂ : RamanujanSelberg.G D.K D.N → ℂ) (φ' : RamanujanSelberg.G D'.K D'.N → ℂ), IsInv φ₁ → IsInv φ₂ → IsCuspidalBaseChange₃ φ₁ φ' → IsCuspidalBaseChange₃ φ₂ φ' →
    ArtinGalois.Aut.SatakeSpan φ₁ = ArtinGalois.Aut.SatakeSpan φ₂
def TwistedEulerPolynomialsAnalytic [CanP] : Prop := AllF fun B D _ _ φ0 𝓕 => ∀ (w : RamanujanSelberg.Pl D.K) (η : Gal D.K →* ℂˣ) (m : ℕ), (B.p : 𝓞 D.K) ∉ w.asIdeal →
  D.LiesAbovePlaceSet₂ D.S0 w → (∃ v : RamanujanSelberg.Pl D.F, PlaceLiesAbove w v ∧ D.nn ≤ v.asIdeal) → 0 < m → η ^ m = 1 → IsOpen (η.ker : Set (Gal D.K)) →
  (∀ z : Ql B.p, z ^ m = 1 → ∃ t, 𝓕.x0 t = z) →
  (∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ0 V → ∀ u, LocalCorrespondence.LF.deg u = 0 → V.ρ u ^ m = 1) →
  ∃ H : 𝓕.TT[X], ∀ χ x Fs, 𝓕.Appr χ x Fs → ∃ P : ℕ → (Ql B.p)[X],
    (∀ᶠ n in NatHyperfilter₂, EulTw B w (Fs n) η (P n)) ∧ PolynomialTendsto P (H.map x)
def TwistedEulerAnalyticImplication : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → TwistedEulerPolynomialsAnalytic
def N_F12_seed : Prop := ∀ [CanP], AutomorphicInputs → BaseChangeTowerProperties → AxisWeightMapUnique → TwistedFormsAreAnchors → L8a → SeedIsBaseChange
def N_F12_0 : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → ApiRec → CyclicGeneratorAction
def N_F12_1a : Prop := ∀ [CanP], Up → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → ExistsEisensteinPolynomial → L8b → CyclicGeneratorAction → ComponentAnchorEtale
def InvariantDescentImplication : Prop := ∀ [CanP], AutomorphicInputs → BaseChangeTowerProperties → InvariantCyclicDescent
def FixedComponentDescentImplication : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FinOrderCharsZariskiDense → FamilyThroughAnchorTheorems → BaseChangeTowerProperties → ArtinGalois.FA.F_degree → L7b → FamilyLevelIndependence → FamilyBaseChangeTheorem →
  FamilyChangeOfDatum → FamilyAxisTheorem → CyclicGeneratorAction → ComponentAnchorEtale → InvariantCyclicDescent → TwistedEulerPolynomialsAnalytic → FixedComponentCyclicDescent
def N_F12_3 : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems → ArtinGalois.FA.CharpolyRootsAtPoint → ApiRec → FamilyLevelIndependence → FamilyBaseChangeTheorem → FamilyChangeOfDatum → FamilyComparisonProposition
end ArtinGalois.Fam

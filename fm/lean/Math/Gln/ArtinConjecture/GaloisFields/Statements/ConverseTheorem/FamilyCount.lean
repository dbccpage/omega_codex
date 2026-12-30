import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.AsaiMasses
import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GeometricSide
import Gln.ArtinConjecture.GaloisFields.Statements.FamilySystems.Defs
import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Statement
import Gln.ArtinConjecture.GaloisFields.Statements.InducedDatum.FamilyMoments
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
noncomputable section
namespace ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers
def ForAllNumberFieldExtensions (P : ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], Prop) : Prop :=
  ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], P F k
structure LocalWhittakerBounds : Prop where
  deep : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => SplitDeepPlaceWhittakerBound (F := F) (k := k)
  fix : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => SplitFixedPlaceWhittakerVectors (F := F) (k := k)
  b : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => SplitWhittakerProductFormula (F := F) (k := k)
  outS : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => SplitUnramifiedWhittakerValue (F := F) (k := k)
  outI : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => InertUnramifiedWhittakerValue (F := F) (k := k)
  inf : ArchimedeanTestFunctionExists
  id : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => LocalIdentityAllFinitePlaces (F := F) (k := k)
  l5 : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => FlickerGammaFactorExists (F := F) (k := k)
  l5s : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => SplitFlickerGammaFactorExists (F := F) (k := k)
def FamCount : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], BaseField k → ∀ Tw : Tower2 k, ∃ C : ℝ, ∀ e,
  (Tw.Floor e).Finite ∧ {i : ArtinGalois.PW.Fam Tw | i.1 = e}.Finite ∧ ({i : ArtinGalois.PW.Fam Tw | i.1 = e}.ncard : ℝ) ≤ C * Tw.T e ^ ((Tw.N : ℝ) / 2)
def TwEx : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k], (BaseField' k → BaseField k) ∧
  ∃ hS : Setting k k k k, Nonempty (ArtinGalois.TwistedNonvanishingTowers₂.Twist k k k k hS)
def FamilyConvexityReduction : Prop := Tree → SatakeBoundAndDual → EulerFactorUniformBound → L1D
def NAs : Prop := In → Tree → SatakeBoundAndDual → AsaiSignTwistExists → AsaiContinuation
def GroupMomentLemmaReduction : Prop := SatakeBoundAndDual → ArtinGalois.PW.PlAx → ArtinGalois.PW.CompactGroupMomentBounds → L6
def GroupMomentMeanReduction : Prop := SatakeBoundAndDual → ArtinGalois.PW.PlAx → ArtinGalois.PW.CompactGroupMomentBounds → L6 → L6H
def FamilySystemReduction : Prop := Tree → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → SatakeBoundAndDual
def TwistedFunctionalEquationReduction : Prop := Tree → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → SatakeBoundAndDual → TensorConductorInequality → CondDeep → ArtinGalois.EllipticPrimeRank.E1 → EllipticParameterPrimeRank → FamilyFunctionalEquation₃
def NWt : Prop := Tree → ArtinGalois.LocalGlobalCompatibilityInputs.CompTw → SatakeBoundAndDual → TensorConductorInequality → CondDeep → ArtinGalois.EllipticPrimeRank.E1 → EllipticParameterPrimeRank → AsaiContinuation → L1D → WeightSizeAndSymmetry
def NNe : Prop := Tree → LabesseBaseChange → CompactUnitaryTraceFormula → ArtinGalois.EllipticPrimeRank.E1 → PrimeRankTowersExist
def NTwA : Prop := ArtinGalois.LocalGlobalCompatibilityInputs.Glob → Tree → TensorConductorInequality → AsaiSignTwistExists
def GlobalEpsilonOfConductorFormula : Prop := Tree → TensorConductorInequality → UniformEpsilonGammaBound
def GlobalExistenceOfTraceFormula : Prop := LocalCorrespondence.LLC → CompactUnitaryTraceFormula → GlEx
def NSysEx : Prop := In → Tree → SatakeG → LocalWhittakerBounds → ArtinGalois.EllipticPrimeRank.E1 → AsaiContinuation → SysEx
def NSpecN : Prop := In → Tree → SatakeG → FamCount → SpectralSideExpansion
def OrbitSumOfRelevantOrbits : Prop := ArtinGalois.KA.RelevantOrbitClassification → ArtinGalois.KA.RelevantOrbitMinorIndex → OrbitDecomposition₄
def NSliceN : Prop := SliceN
def LimitMeasureOfSlices : Prop := Tree → SliceN → SpectralMeasureExistsBounded → LamN
def SpectralSliceBoundReduction : Prop := Tree → SliceN → SpectralMeasureExistsBounded → SMb → SMc → L4N
def LocalSliceMomentReduction : Prop := Tree → SatakeBoundAndDual → LocalWhittakerBounds → SliceN → SpectralMeasureExistsBounded → SMb → L6 → L7N
def NMassN : Prop := In → Tree → SatakeG → LocalWhittakerBounds → TensorConductorInequality → EllipticParameterPrimeRank → FamCount → AsaiContinuation → MassEstimate
def CoefficientsOfMomentBounds : Prop := ArtinGalois.PW.PlAx → ArtinGalois.PW.CompactGroupMomentBounds → Coef
def GeometricSideClaim : Prop := GeometricSideAssembly₂
def TestPolynomialZeroCase : Prop := P8zero
def TestPolynomialEstimate : Prop := InductionStepIdentityOfRank
def FamilyCountThirdClaim : Prop := S3
def NS3a : Prop := S3a
def FamilyCountFourthClaim : Prop := S4
def NFin5Z : Prop := ExplicitMassTheoremOfBounds
def FamilyCountAuxiliaryClaim : Prop := FamilyMassCauchySchwarzOfBounds
def NFamCount : Prop := Tree → BrumleyThornerZaman → ArtinGalois.EllipticPrimeRank.E1 → EllipticParameterPrimeRank → FamCount
def TowerExistenceOfHeckeCharacter : Prop := ArtinGalois.LocalGlobalCompatibilityInputs.HeckeCharacterRankOneForm → TwEx
def NWtE : Prop := ArtinGalois.PW.PlAx → ArtinGalois.PW.CompactGroupMomentBounds → ArtinGalois.PW.A4true → Tree → TwEx → FamCount → FamilyMassCauchySchwarz → ArtinGalois.FamilyMoments.WtE
def Join : Prop := P8zero → InductionStepIdentityOfRank → S3 → S3a → S4 → ExplicitMassTheoremOfBounds → FamilyMassCauchySchwarzOfBounds → Ana → FamilyMassCauchySchwarz ∧ ArtinGalois.PW.PrimeRankSupercuspidalTowerBound
end ArtinGalois.BaseChangeLemmaOfInputs

import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.AsaiPositivity
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.MeasurableDensities
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MeanLocalContinuation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.BaseChangeLemmaOfInputs
open ArtinGalois.EllipticWhittakerLocal ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicAnalyticInputs
structure LocalWhittakerBounds₂ : Prop where
  deep : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => SplitDeepPlaceWhittakerBound (F := F) (k := k)
  fix : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => SplitFixedPlaceWhittakerVectors (F := F) (k := k)
  b : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => SplitWhittakerProductFormula (F := F) (k := k)
  outS : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => SplitUnramifiedWhittakerValue (F := F) (k := k)
  outI : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => InertUnramifiedWhittakerValue (F := F) (k := k)
  inf : ArchimedeanTestFunctionExists
  l5 : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => FlickerGammaFactorExists (F := F) (k := k)
  l5s : ForAllNumberFieldExtensions fun F k _ _ _ _ _ => SplitFlickerGammaFactorExists (F := F) (k := k)
def YSysEx : Prop := ConjStd → SpanLoc → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.LocalGlobalCompatibilityInputs.One → WeylSU → WeylIntegrationSymplectic → ArtinGalois.PW.MemShape → EllPar → SphericalCuspFormTranslate → SupercuspidalFinitenessUniform →
  In → Tree → SatakeG → LocalWhittakerBounds₂ → ArtinGalois.EllipticPrimeRank.E1 → AsaiContinuation → SysEx
end ArtinGalois.BaseChangeLemmaOfInputs
namespace ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses
def Lift' : Prop := ArtinGalois.PW.MemShape → In → Tree → SatakeG → LocalWhittakerBounds₂ → TensorConductorInequality → EllipticParameterPrimeRank → FamCount → AsaiContinuation →
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (n : ℕ) (Tw : Tower2 k), 1 ≤ n → Tw.N = 2 * n + 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ i τ, ∃ π : Form k, Match T gc Tw n i τ π ∧ ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1 ≤ C * (W0 T Tw n gc).X i

def AsPos' : Prop := ArtinGalois.PW.MemShape → In → Tree → SatakeG → LocalWhittakerBounds₂ → TensorConductorInequality → EllipticParameterPrimeRank → FamCount → AsaiContinuation →
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (n : ℕ) (Tw : Tower2 k), 1 ≤ n → Tw.N = 2 * n + 1 →
    ∀ i τ (π : Form k), Match T gc Tw n i τ π → ∃ x : ℝ, 0 < x ∧
      AsC (W0 T Tw n gc) (-1) π 0 = 0 ∧ deriv (AsC (W0 T Tw n gc) (-1) π) 0 = x

def MassId' : Prop := SysCen → SpanLoc → SchurS → ArtinGalois.PW.MemShape → ArtinGalois.SliceCentralCharacter.SpectralSideExpansion → ArtinGalois.BaseChangeIntermediate.NearPar → In → Tree → SatakeG → LocalWhittakerBounds₂ → TensorConductorInequality → EllipticParameterPrimeRank → FamCount → AsaiContinuation →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ S : Sys T Tw n gc g κ O, ∃ c : ℂ, ∀ i τ (π : Form k) (B : ℝ), Match T gc Tw n i τ π → IsLocalFactorProduct S i B →
      massOf S i τ * deriv (AsC (W0 T Tw n gc) (-1) π) 0 = c * B

def BvS' : Prop := SchurS → ArtinGalois.PW.MemShape → ArtinGalois.SliceCentralCharacter.SpectralSideExpansion → ArtinGalois.BaseChangeIntermediate.NearPar → In → Tree → SatakeG → LocalWhittakerBounds₂ → TensorConductorInequality → EllipticParameterPrimeRank → FamCount → AsaiContinuation →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ S : Sys T Tw n gc g κ O, let W := W0 T Tw n gc
      (∀ i, ∃ B, IsLocalFactorProduct S i B) ∧ ∃ C : ℝ, 0 < C ∧ ∀ i B, IsLocalFactorProduct S i B →
        C⁻¹ * W.T i ^ (-(W.N * (W.N - 1) / 4 : ℝ)) ≤ B ∧ B ≤ C * W.T i ^ (-(W.N * (W.N - 1) / 4 : ℝ))

def YId : Prop := AsPos' → FiniteCentralCharacterProperty → CenInf → ConjStd → SatakeBoundAndDual → MassId'
def AsaiPositivityForLocalData : Prop := MemShape → ArtinGalois.BaseChangeIntermediate.NearPar → SpanLoc → FiniteCentralCharacterProperty → CenInf → ConjStd → SatakeBoundAndDual → AsaiSignTwistExists → L1D → AsPos'
def LiftOfConductors : Prop := MemShape → ArtinGalois.BaseChangeIntermediate.NearPar → SpanLoc → EllPar → SphericalCuspFormTranslate → IsArtinConductorExponent → WeilDeligneDictionary.Conductors → Lift'
def YBv : Prop := SpanLoc → SupercuspidalFinitenessUniform → EllPar → SphericalCuspFormTranslate → BvS'
def J4 : Prop := SysCen → SpanLoc → MassId' → BvS' → SchurS → SpectralSideExpansion → MemShape → ArtinGalois.BaseChangeIntermediate.NearPar → Lift' → AsPos' →
  In → Tree → SatakeG → LocalWhittakerBounds₂ → TensorConductorInequality → EllipticParameterPrimeRank → FamCount → AsaiContinuation → MassEstimate
end ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
namespace ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs
def NormalisationOfLocalBounds : Prop := Tree → ArtinGalois.BaseChangeIntermediate.NearPar → SatakeBoundAndDual → LocalWhittakerBounds₂ → L6 → ArtinGalois.AutomorphicHeckeAnalysis.L6.MeanFactorsOverPlaces → ArtinGalois.AutomorphicHeckeAnalysis.L6.LocalMeanContinuationBound → TrEx → TrMeas → WeylSU → WeylIntegrationSymplectic →
  ArtinGalois.PW.MemShape → LocalMeanProductLimitClaim
end ArtinGalois.AutomorphicHeckeAnalysis.DensityFactorLocalData

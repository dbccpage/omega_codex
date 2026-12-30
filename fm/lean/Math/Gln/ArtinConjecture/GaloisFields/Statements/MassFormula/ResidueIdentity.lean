import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.LocalDataLift
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces

def Hyps : Prop := AsPos' ∧ FiniteCentralCharacterProperty ∧ CenInf ∧ ConjStd ∧ SatakeBoundAndDual ∧ SysCen ∧ SpanLoc ∧ SchurS ∧ ArtinGalois.PW.MemShape ∧ ArtinGalois.SliceCentralCharacter.SpectralSideExpansion ∧
  ArtinGalois.BaseChangeIntermediate.NearPar ∧ In ∧ Tree ∧ SatakeG ∧ LocalWhittakerBounds₂ ∧ TensorConductorInequality ∧ EllipticParameterPrimeRank ∧ FamCount ∧ AsaiContinuation

def ResId : Prop := AsaiContinuation → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (n : ℕ) (Tw : Tower2 k), 1 ≤ n → Tw.N = 2 * n + 1 →
  ∀ i τ (π : Form k), Match T gc Tw n i τ π → AsC (W0 T Tw n gc) (-1) π 0 = 0 →
    (((W0 T Tw n gc).Res π : ℝ) : ℂ) = 2 * AsC (W0 T Tw n gc) 1 π 0 * deriv (AsC (W0 T Tw n gc) (-1) π) 0

def ResPos : Prop := Hyps → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (n : ℕ) (Tw : Tower2 k), 1 ≤ n → Tw.N = 2 * n + 1 →
  ∀ i τ (π : Form k), Match T gc Tw n i τ π → 0 < (W0 T Tw n gc).Res π

def MassUniq : Prop := Hyps → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (n : ℕ) (Tw : Tower2 k), 1 ≤ n → Tw.N = 2 * n + 1 →
  ∀ i (m m' : ArtinGalois.PW.Mem Tw i → ℂ), (∀ μ, IsSupportedOffS T Tw n gc μ →
    ∑ᶠ τ : ArtinGalois.PW.Mem Tw i, m τ * mon T Tw n gc i μ ((W0 T Tw n gc).ev i τ).2 =
    ∑ᶠ τ : ArtinGalois.PW.Mem Tw i, m' τ * mon T Tw n gc i μ ((W0 T Tw n gc).ev i τ).2) → m = m'

def SpecA : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ∃ a : ℂ, ∀ i (B : ℝ), IsLocalFactorProduct S i B → ∃ m : ArtinGalois.PW.Mem Tw i → ℂ,
    (∀ μ, IsSupportedOffS T Tw n gc μ → (g.Z _).WhittakerCoefficientAt (g.θ (S.Φ i μ)) 1 =
      ∑ᶠ τ : ArtinGalois.PW.Mem Tw i, m τ * mon T Tw n gc i μ ((W0 T Tw n gc).ev i τ).2) ∧
    ∀ τ (π : Form k), Match T gc Tw n i τ π → m τ * (((W0 T Tw n gc).Res π : ℝ) : ℂ) = a * B * AsC (W0 T Tw n gc) 1 π 0

end ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces

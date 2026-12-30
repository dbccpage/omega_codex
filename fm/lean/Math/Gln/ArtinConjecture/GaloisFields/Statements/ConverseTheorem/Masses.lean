import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
import Gln.ArtinConjecture.GaloisFields.Assembly.PrimeRankTowers.SatakeShape
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def Match (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (Tw : Tower2 k) (n : ℕ) (i : ArtinGalois.PW.Fam Tw)
    (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) : Prop := let W := W0 T Tw n gc
  π.out.1.n = W.N ∧ ∀ p, pl p ∉ W.S → W.dat π p = W.tracePowerAtPrime i p (W.ev i τ).2 / (Real.sqrt (deg p * nm p) : ℂ)

def Lift : Prop := ArtinGalois.PW.MemShape → In → Tree → SatakeG → LocalWhittakerBounds → TensorConductorInequality → EllipticParameterPrimeRank → FamCount → AsaiContinuation →
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (n : ℕ) (Tw : Tower2 k), 1 ≤ n → Tw.N = 2 * n + 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ i τ, ∃ π : Form k, Match T gc Tw n i τ π ∧ ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1 ≤ C * (W0 T Tw n gc).X i

def AsPos : Prop := ArtinGalois.PW.MemShape → In → Tree → SatakeG → LocalWhittakerBounds → TensorConductorInequality → EllipticParameterPrimeRank → FamCount → AsaiContinuation →
  ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (n : ℕ) (Tw : Tower2 k), 1 ≤ n → Tw.N = 2 * n + 1 →
    ∀ i τ (π : Form k), Match T gc Tw n i τ π → ∃ x : ℝ, 0 < x ∧
      AsC (W0 T Tw n gc) (-1) π 0 = 0 ∧ deriv (AsC (W0 T Tw n gc) (-1) π) 0 = x

def MassAsaiProductFormula : Prop := ArtinGalois.PW.MemShape → In → Tree → SatakeG → LocalWhittakerBounds → TensorConductorInequality → EllipticParameterPrimeRank → FamCount → AsaiContinuation →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) (G : GeometricSideData Tw n), S.HasSpectralMasses G → let W := W0 T Tw n gc
      ∃ (c : ℂ) (C : ℝ), 0 < C ∧ ∀ i τ (π : Form k), Match T gc Tw n i τ π → ∃ b : ℝ,
        C⁻¹ * W.T i ^ (-(W.N * (W.N - 1) / 4 : ℝ)) ≤ b ∧ b ≤ C * W.T i ^ (-(W.N * (W.N - 1) / 4 : ℝ)) ∧
        G.m i τ * deriv (AsC W (-1) π) 0 = c * b

def MassLiftInput : Prop := Lift
def XAsPos : Prop := AsPos
def J : Prop := MassLiftInput → XAsPos → ArtinGalois.BaseChangeLemmaOfInputs.NMassN
end ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses

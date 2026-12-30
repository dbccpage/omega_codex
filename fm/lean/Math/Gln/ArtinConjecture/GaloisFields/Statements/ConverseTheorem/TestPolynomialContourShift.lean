import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.TestPolynomialMeanBound
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Pt
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

def ContinuedCutSeriesMean (R : ℕ) (i : Fam Tw) {m m' : ℕ} (π : Fin m → Form k) (π' : Fin m' → Form k) (s : Fin m' → ℂ) (Y : ℝ)
    (u : Fin m → ℂ) : ℂ :=
  ContinuedMean (W0 T Tw n gc) (th R) i
    (fun g => cut (QuadraticExpSeries (fun p => fun h => (W0 T Tw n gc).x i p h)) (bd T Tw n gc π u) Y g) π' s

def MeanCut : Prop := Ana → ArtinGalois.SliceCentralCharacter.Coef → ∀ R r, r < R → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc =>
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ) (B : ℝ), 1 ≤ B → ∀ (i : Fam Tw) (Y : ℝ), 1 ≤ Y →
    ∀ (m' : ℕ) (π' : Fin m' → Form k), ∑ a, (base T).rank (π' a) ≤ R → ∀ σ θ : ℝ, 0 ≤ θ → θ ≤ th R / 100 → θ ≤ σ →
    ∀ s : Fin m' → ℂ, (∀ j, |(s j).re - σ| ≤ θ) →
      ContinuedMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i c.2.1 x Y) π' s =
        ((2 * Real.pi : ℂ) ^ (c.1 : ℕ))⁻¹ *
          ∫ t, wt T Tw n gc i c.2.1 x (line B t) * ContinuedCutSeriesMean T Tw n gc R i c.2.1 π' s Y (line B t)

def LineFull : Prop := Ana → ArtinGalois.SliceCentralCharacter.Coef → ∀ R r, r < R → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc =>
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ) (σ θ κ B : ℝ), 0 ≤ θ → θ ≤ th R / 100 → θ ≤ σ →
    σ + θ + 1 ≤ κ → κ ≤ B → ∀ (i : Fam Tw) (m' : ℕ) (π' : Fin m' → Form k), ∑ a, (base T).rank (π' a) ≤ R →
    ∀ s : Fin m' → ℂ, (∀ j, |(s j).re - σ| ≤ θ) →
      ∫ t, TestMeanIntegrand T Tw n gc R i c.2.1 x π' s (line κ t) = ∫ t, TestMeanIntegrand T Tw n gc R i c.2.1 x π' s (line B t)

def Tail : Prop := Ana → ArtinGalois.SliceCentralCharacter.Coef → ∀ R r, r < R → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc =>
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∃ O₁ : ℝ,
  ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ) (σ θ B : ℝ), 0 ≤ θ → θ ≤ th R / 100 → θ ≤ σ →
    σ + θ + 1 ≤ B → ∃ K₀ : ℝ,
    ∀ (i : Fam Tw) (Y : ℝ), 1 ≤ Y → ∀ (m' : ℕ) (π' : Fin m' → Form k), ∑ a, (base T).rank (π' a) ≤ R →
    ∀ s : Fin m' → ℂ, (∀ j, |(s j).re - σ| ≤ θ) →
      ‖((2 * Real.pi : ℂ) ^ (c.1 : ℕ))⁻¹ *
          (∫ t, wt T Tw n gc i c.2.1 x (line B t) * ContinuedCutSeriesMean T Tw n gc R i c.2.1 π' s Y (line B t)) -
        ((2 * Real.pi : ℂ) ^ (c.1 : ℕ))⁻¹ * ∫ t, TestMeanIntegrand T Tw n gc R i c.2.1 x π' s (line B t)‖ ≤
      K₀ * (W0 T Tw n gc).X i ^ (((r + 1 : ℕ) : ℝ) * B) * Y ^ (σ + θ + O₁ - B)

def CommonTestPolynomialMean : Prop := Ana → ∀ R r, r < R → P8 R r → Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n G η C O M₀ =>
  ∃ O₁ : ℝ, ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ) (σ θ κ B : ℝ), 0 ≤ θ → θ ≤ th R / 100 → θ ≤ σ →
    σ + θ + 1 ≤ κ → κ ≤ B → ∃ K₀ : ℝ,
    ∀ (i : Fam Tw) (Y : ℝ), 1 ≤ Y → ∀ (m' : ℕ) (π' : Fin m' → Form k), ∑ a, (base T).rank (π' a) ≤ R →
    ∀ s : Fin m' → ℂ, (∀ j, |(s j).re - σ| ≤ θ) →
      ‖ContinuedMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i c.2.1 x Y) π' s -
        ((2 * Real.pi : ℂ) ^ (c.1 : ℕ))⁻¹ * ∫ t, TestMeanIntegrand T Tw n gc R i c.2.1 x π' s (line κ t)‖ ≤
      K₀ * (W0 T Tw n gc).X i ^ (((r + 1 : ℕ) : ℝ) * B) * Y ^ (σ + θ + O₁ - B)

def XMeanCut : Prop := MeanCut
def ContourShiftTailInput : Prop := Tail
def J : Prop := XMeanCut → ContourShiftTailInput → ArtinGalois.AutomorphicHeckeAnalysis.Pl.TestMeansOfCoefficients ∧ ArtinGalois.AutomorphicHeckeAnalysis.Pl.XMeanTest2
end ArtinGalois.AutomorphicHeckeAnalysis.Pt

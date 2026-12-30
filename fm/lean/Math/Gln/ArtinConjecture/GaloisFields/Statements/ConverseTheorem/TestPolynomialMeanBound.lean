import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MatchedResidues
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Pl
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

def TestMeanIntegrand (R : ℕ) (i : Fam Tw) {m m' : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (π' : Fin m' → Form k)
    (s : Fin m' → ℂ) (u : Fin m → ℂ) : ℂ :=
  wt T Tw n gc i π x u * D (bd T Tw n gc π u) (ShiftedDualDifferenceSum T Tw n gc π' s) *
    ContinuedDifferenceMean T Tw n gc R i 1 π' (Fin.append (fun a => conjugateDualForm (π' a)) π) (s, Fin.append (-s) u)
def MatchedPoleProduct {m m' : ℕ} (π : Fin m → Form k) (π' : Fin m' → Form k) (s : Fin m' → ℂ) (u : Fin m → ℂ) : ℂ :=
  ∏ a, ∏ b, if π a = π' b then u a - s b else 1

def MeanTest2 : Prop := Ana → ∀ R r, r < R → P8 R r → Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n G η C O M₀ =>
  ∃ O₁ : ℝ, ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ) (σ θ κ B : ℝ), 0 < θ → θ ≤ th R / 100 → θ ≤ σ →
    σ + θ + 1 ≤ κ → κ ≤ B → ∃ K₀ : ℝ,
    ∀ (i : Fam Tw) (Y : ℝ), 1 ≤ Y → ∀ (m' : ℕ) (π' : Fin m' → Form k), ∑ a, (base T).rank (π' a) ≤ R →
    ∀ s : Fin m' → ℂ, (∀ j, |(s j).re - σ| ≤ θ) →
      ‖ContinuedMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i c.2.1 x Y) π' s -
        ((2 * Real.pi : ℂ) ^ (c.1 : ℕ))⁻¹ * ∫ t, TestMeanIntegrand T Tw n gc R i c.2.1 x π' s (line κ t)‖ ≤
      K₀ * (W0 T Tw n gc).X i ^ (((r + 1 : ℕ) : ℝ) * B) * Y ^ (σ + θ + O₁ - B)

def ContPsi : Prop := Ana → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ (C₂ C₃ : ℝ) (n₀ : ℕ), ∀ n ≥ n₀,
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (m : ℕ) (π : Fin m → Form k) (x : Fin m → ℂ) (σ θ κ' κ : ℝ),
    ∑ a, (base T).rank (π a) ≤ R → 0 < θ → θ ≤ th R / 100 → θ ≤ σ → -(th R / 20) ≤ κ' → 2 * θ ≤ κ' + σ →
    κ' < σ - θ → σ + θ + 1 ≤ κ → ∃ K₁ : ℝ,
    ∀ (i : Fam Tw) (m' : ℕ) (π' : Fin m' → Form k), ∑ b, (base T).rank (π' b) ≤ R →
    ∀ s : Fin m' → ℂ, (∀ j, |(s j).re - σ| ≤ θ) → ∃ Ψ : (Fin m → ℂ) → ℂ,
      (∃ U : Set (Fin m → ℂ), IsOpen U ∧ {u | ∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ} ⊆ U ∧ DifferentiableOn ℂ Ψ U) ∧
      (∀ t : Fin m → ℝ, Ψ (line κ t) = TestMeanIntegrand T Tw n gc R i π x π' s (line κ t) * MatchedPoleProduct π π' s (line κ t)) ∧
      ∀ u : Fin m → ℂ, (∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ) →
        ‖Ψ u‖ ≤ K₁ * (∏ b, (base T).cond (π' b) * (1 + ‖s b‖)) ^ (C₂ * (σ + 1 - κ')) *
          (W0 T Tw n gc).T i ^ C₃ * (W0 T Tw n gc).X i ^ (∑ a, ((base T).rank (π a) : ℝ) * (u a).re) *
          ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ)

def MultivariableMaximumPrinciple : Prop := ∀ (m : ℕ) (θ : ℝ), 0 < θ → ∃ ρ > (0 : ℝ), ∀ (F : (Fin m → ℂ) → ℂ) (w : Fin m → ℂ) (A : ℝ),
  (∃ U : Set (Fin m → ℂ), IsOpen U ∧ {s | ∀ j, ‖s j - w j‖ ≤ θ} ⊆ U ∧ DifferentiableOn ℂ F U) →
  (∀ s : Fin m → ℂ, (∀ j, ‖s j - w j‖ ≤ θ) → (∀ j j', j ≠ j' → ρ ≤ ‖s j - s j'‖) → ‖F s‖ ≤ A) → ‖F w‖ ≤ A

def ResBd : Prop := Ana → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R r, r < R → ∃ (C₂ C₃ : ℝ) (n₀ : ℕ), ∀ n ≥ n₀,
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ) (ρ : ℝ), 0 < ρ → ∃ K₁ : ℝ,
    ∀ (i : Fam Tw), ∀ r' ∈ Finset.Icc 1 r, ∀ (c' : Cf (base T) r') (s : Fin c'.1 → ℂ),
    (∀ j, |(s j).re - th R / 10| ≤ th R / (100 * (R + 1))) → (∀ j j', j ≠ j' → ρ ≤ ‖s j - s j'‖) →
      ‖((2 * Real.pi : ℂ) ^ (c.1 : ℕ))⁻¹ *
          ∫ t, TestMeanIntegrand T Tw n gc R i c.2.1 x c'.2.1 s (line (th R / 10 + th R / (100 * (R + 1)) + 1) t)‖ ≤
        K₁ * (∏ b, (base T).cond (c'.2.1 b) * (1 + ‖s b‖)) ^ C₂ * (W0 T Tw n gc).T i ^ C₃ *
          (W0 T Tw n gc).X i ^ ((r' : ℝ) * (th R / 10 + th R / (100 * (R + 1))) - th R / 20)

def XResBd : Prop := ContPsi → ResExp → ResBd
def LowRankBoundOfMaximumPrinciple : Prop := TestPolynomialLengthBound → MeanTest2 → MultivariableMaximumPrinciple → ResBd → TestPolynomialLowRankTerms
def ResidueExpansionOfMaximumPrinciple : Prop := ArtinGalois.BaseChangeLemmaOfInputs.MeanOne → ArtinGalois.SliceCentralCharacter.Coef → TestPolynomialLengthBound → MeanTest → MeanTest2 → ResExp → ContPsi → MultivariableMaximumPrinciple → TermEqMatchedResidues
def TestMeansOfCoefficients : Prop := ArtinGalois.SliceCentralCharacter.Coef → MeanTest2 ∧ MeanTest
def YZero2 : Prop := ArtinGalois.SliceCentralCharacter.Coef → TestPolynomialLengthBound → MeanTest → ResExp → ContPsi → TestPolynomialRankZeroTerm

def XMeanTest2 : Prop := ArtinGalois.SliceCentralCharacter.Coef → MeanTest2
def XContPsi : Prop := ContPsi
def MaximumPrincipleInput : Prop := MultivariableMaximumPrinciple
def J : Prop := XMeanTest2 → XContPsi → MaximumPrincipleInput → TestPolynomialLengthBound → ResExp → TestPolynomialLowRankTerms
end ArtinGalois.AutomorphicHeckeAnalysis.Pl

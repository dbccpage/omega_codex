import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.LowerBound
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

def PsiE (R : ℕ) (i : Fam Tw) {m m' : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (π' : Fin m' → Form k) (s : Fin m' → ℂ)
    (u : Fin m → ℂ) : ℂ := let W := W0 T Tw n gc
  exp (∑ a, (u a ^ 2 + x a * u a)) * (∏ a, 2 * AsC W 1 (π a) (u a)) *
    (∏ a, ∏ b, if a < b then (if π a = conjugateDualForm (π b) then 1 else u a + u b) * DEz W (π a) (conjugateDualForm (π b)) (u a + u b) else 1) *
    (∏ a, ∏ b, if a ≠ b ∧ π a = π b then u a - u b else 1) * (∏ a, eps Tw i (π a) (u a))⁻¹ *
    (∏ a, ∏ b, DEz W (π a) (π' b) (u a - s b) * exp (-pr (sh (W.dat (π a)) (u a + s b)) (W.dat (π' b)))) *
    ContinuedDifferenceMean T Tw n gc R i 1 π' (Fin.append (fun a => conjugateDualForm (π' a)) π) (s, Fin.append (-s) u)
def ContPsi2 : Prop := Ana → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ (C₂ C₃ : ℝ) (n₀ : ℕ), ∀ n ≥ n₀,
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ (m : ℕ) (π : Fin m → Form k) (x : Fin m → ℂ) (σ θ κ' κ : ℝ),
    ∑ a, (base T).rank (π a) ≤ R → 0 < θ → θ ≤ th R / 100 → θ ≤ σ → -(th R / 20) ≤ κ' → 2 * θ ≤ κ' + σ →
    κ' < σ - θ → σ + θ + 1 ≤ κ → ∃ K₁ : ℝ,
    ∀ (i : Fam Tw) (m' : ℕ) (π' : Fin m' → Form k), ∑ b, (base T).rank (π' b) ≤ R →
    ∀ s : Fin m' → ℂ, (∀ j, |(s j).re - σ| ≤ θ) → let Ψ := PsiE T Tw n gc R i π x π' s
      (∃ U : Set (Fin m → ℂ), IsOpen U ∧ {u | ∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ} ⊆ U ∧ DifferentiableOn ℂ Ψ U) ∧
      (∀ t : Fin m → ℝ, Ψ (line κ t) = TestMeanIntegrand T Tw n gc R i π x π' s (line κ t) * MatchedPoleProduct π π' s (line κ t)) ∧
      ∀ u : Fin m → ℂ, (∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ) →
        ‖Ψ u‖ ≤ K₁ * (∏ b, (base T).cond (π' b) * (1 + ‖s b‖)) ^ (C₂ * (σ + 1 - κ')) *
          (W0 T Tw n gc).T i ^ C₃ * (W0 T Tw n gc).X i ^ (∑ a, ((base T).rank (π a) : ℝ) * (u a).re) *
          ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ)

def XCont2 : Prop := ContPsi2 ∧ ContPsi
def J3 : Prop := MeanTest2 → ContPsi2 → MultivariableMaximumPrinciple → TestPolynomialLengthBound → ResExp → TestPolynomialLowRankTerms
def ExpansionOfZetaContinuation : Prop := ArtinGalois.BaseChangeLemmaOfInputs.MeanOne → ArtinGalois.SliceCentralCharacter.Coef → TestPolynomialLengthBound → MeanTest → MeanTest2 → ResExp → ContPsi2 → MultivariableMaximumPrinciple → TermEqMatchedResidues
end ArtinGalois.AutomorphicHeckeAnalysis.Pl

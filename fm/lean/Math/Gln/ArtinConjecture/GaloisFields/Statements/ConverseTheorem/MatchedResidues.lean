import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.SpectralCoefficients
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.MatchedResidueSum
end ArtinGaloisProofs.MatchedResidueSum

namespace ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues
open ArtinGalois.AutomorphicHeckeAnalysis
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

def ContinuedDifferenceMean (R : ℕ) (i : Fam Tw) (f : (W0 T Tw n gc).K → ℂ) {m m' : ℕ} (π : Fin m → Form k) (ρ : Fin m' → Form k)
    (z : (Fin m → ℂ) × (Fin m' → ℂ)) : ℂ :=
  if h : ∃ G, IsMean (W0 T Tw n gc) (th R) i f π ρ G then h.choose z else 0
def ShiftedDualDifferenceSum {m : ℕ} (π : Fin m → Form k) (s : Fin m → ℂ) : (base T).P → ℂ :=
  ∑ a, (sh ((W0 T Tw n gc).dat (conjugateDualForm (π a))) (-s a) - sh ((W0 T Tw n gc).dat (π a)) (s a))
def LeftSideIntegrand {m : ℕ} (π : Fin m → Form k) (M : ℝ) (x : Fin m → ℂ) (t : Fin m → ℝ) : ℂ := let W := W0 T Tw n gc
  g0 x (line M t) * (∏ a, (W.Res (π a) : ℂ)) *
    (∏ a, ∏ b, if a ≠ b then DEz W (π a) (π b) (line M t a - line M t b) else 1) /
    Apm (-1) (∑ a, sh (W.dat (π a)) (line M t a))
def FormMatchings {m m' : ℕ} (π : Fin m → Form k) (π' : Fin m' → Form k) : Finset (Fin m ≃ Fin m') :=
  Finset.univ.filter fun e => ∀ a, π' (e a) = π a
def MatchedResidueSum₂ {m m' : ℕ} (π : Fin m → Form k) (π' : Fin m' → Form k) (M : ℝ) (x : Fin m → ℂ) (t : Fin m' → ℝ) : ℂ :=
  ∑ e ∈ FormMatchings π π', LeftSideIntegrand T Tw n gc π M x (t ∘ e)

def MeanTest : Prop := Ana → ∀ R r, r < R → P8 R r → Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n G η C O M₀ =>
  ∃ O₁ : ℝ, ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ) (σ κ B : ℝ), 0 ≤ σ → σ + 1 ≤ κ → κ ≤ B → ∃ K₀ : ℝ,
    ∀ (i : Fam Tw) (Y : ℝ), 1 ≤ Y → ∀ (m' : ℕ) (π' : Fin m' → Form k), ∑ a, (base T).rank (π' a) ≤ R →
    ∀ t' : Fin m' → ℝ,
      ‖ContinuedMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i c.2.1 x Y) π' (line σ t') -
        ((2 * Real.pi : ℂ) ^ (c.1 : ℕ))⁻¹ * ∫ t, wt T Tw n gc i c.2.1 x (line κ t) *
          D (bd T Tw n gc c.2.1 (line κ t)) (ShiftedDualDifferenceSum T Tw n gc π' (line σ t')) *
          ContinuedDifferenceMean T Tw n gc R i 1 π' (Fin.append (fun a => conjugateDualForm (π' a)) c.2.1)
            (line σ t', Fin.append (-line σ t') (line κ t))‖ ≤
      K₀ * (W0 T Tw n gc).X i ^ (((r + 1 : ℕ) : ℝ) * B) * Y ^ (σ + O₁ - B)

def ResExp : Prop := ∀ (m k₀ : ℕ) (E : Fin m → Fin k₀ → Prop) (p : Fin k₀ → ℂ) (κ' κ A : ℝ) (Ψ : (Fin m → ℂ) → ℂ),
  Function.Injective p → (∀ b, κ' < (p b).re ∧ (p b).re < κ) →
  (∃ U : Set (Fin m → ℂ), IsOpen U ∧ {u | ∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ} ⊆ U ∧ DifferentiableOn ℂ Ψ U) →
  (∀ u : Fin m → ℂ, (∀ a, κ' ≤ (u a).re ∧ (u a).re ≤ κ) → ‖Ψ u‖ ≤ A * ∏ a, (1 + |(u a).im|) ^ (-2 : ℝ)) →
  ∫ t : Fin m → ℝ, Ψ (fun a => (κ : ℂ) + t a * I) / ∏ a, ∏ b, (if E a b then (κ : ℂ) + t a * I - p b else 1) =
    ∑ μ : Fin m → Option (Fin k₀), if (∀ a b, μ a = some b → E a b) then
      (2 * Real.pi : ℂ) ^ (Finset.univ.filter fun a => (μ a).isSome).card *
        ∫ t : {a // μ a = none} → ℝ,
          (fun u : Fin m → ℂ => Ψ u / ∏ a, ∏ b, if E a b ∧ μ a ≠ some b then u a - p b else 1)
            (fun a => if h : μ a = none then (κ' : ℂ) + t ⟨a, h⟩ * I else p ((μ a).get (Option.ne_none_iff_isSome.1 h)))
      else 0

def TermEqMatchedResidues : Prop := Ana → ∀ R r, r < R → P8 R r → Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n G η C O M₀ =>
  ∀ M (Ω : ConfigurationMeasure k), M₀ < M → M < 2 * M₀ → EpsilonIntegralIdentity T gc G R (r + 1) η C O M Ω → ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ),
    ∃ δ : Fam Tw → ℝ, (∀ i, 0 ≤ δ i) ∧
      Tendsto (fun i => δ i * (W0 T Tw n gc).X i ^ (O - ((r + 1 : ℕ) : ℝ) * M) * (W0 T Tw n gc).T i ^ (C * M))
        (GrowingLevelFilter Tw) (𝓝 0) ∧
      ∀ i (c' : Cf (base T) (r + 1)) (t : Fin c'.1 → ℝ),
        ‖(∏ a, eps Tw i (c'.2.1 a) (line M t a)) *
            ContinuedMean (W0 T Tw n gc) (th R) i (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i)) c'.2.1 (line M t) -
          MatchedResidueSum₂ T Tw n gc c.2.1 c'.2.1 M x t‖ ≤
        δ i * (Cc c'.2.1 t ^ (η * M) * ∏ a, ‖eps Tw i (c'.2.1 a) (line M t a)‖)

def MatchedResiduesSumEq : Prop := Ana → ∀ R r, r < R → P8 R r → Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n G η C O M₀ =>
  ∀ M (Ω : ConfigurationMeasure k), M₀ < M → M < 2 * M₀ → EpsilonIntegralIdentity T gc G R (r + 1) η C O M Ω → ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ),
    (∀ c' : Cf (base T) (r + 1), Integrable (fun t => MatchedResidueSum₂ T Tw n gc c.2.1 c'.2.1 M x t * Ω.d c'.2.1 t) (Ω.ν c'.2.1)) ∧
    HasSum (fun c' : Cf (base T) (r + 1) => ((c'.1.val.factorial : ℂ))⁻¹ *
      ∫ t, MatchedResidueSum₂ T Tw n gc c.2.1 c'.2.1 M x t * Ω.d c'.2.1 t ∂Ω.ν c'.2.1) (Lhs T Tw n gc c.2.1 M Ω x)

def LeftSideIntegrable : Prop := Ana → ∀ R r, r < R → P8 R r → Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n G η C O M₀ =>
  ∀ M (Ω : ConfigurationMeasure k), M₀ < M → M < 2 * M₀ → EpsilonIntegralIdentity T gc G R (r + 1) η C O M Ω → ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ),
    Integrable (fun t => LeftSideIntegrand T Tw n gc c.2.1 M x t * Ω.d c.2.1 t) (Ω.ν c.2.1)

def LowRankBoundOfResidueExpansion : Prop := ArtinGalois.SliceCentralCharacter.Coef → TestPolynomialLengthBound → MeanTest → ResExp → TestPolynomialLowRankTerms
def RankZeroBoundOfResidueExpansion : Prop := ArtinGalois.SliceCentralCharacter.Coef → TestPolynomialLengthBound → MeanTest → ResExp → TestPolynomialRankZeroTerm

def XMeanTest : Prop := ArtinGalois.SliceCentralCharacter.Coef → MeanTest
def XResExp : Prop := ResExp
def TermEqResidueOfMean : Prop := ArtinGalois.BaseChangeLemmaOfInputs.MeanOne → ArtinGalois.SliceCentralCharacter.Coef → TestPolynomialLengthBound → MeanTest → ResExp → TermEqMatchedResidues
def J : Prop := XMeanTest → XResExp → TermEqResidueOfMean → ArtinGalois.AutomorphicHeckeAnalysis.TestPolynomialLengthBound → ArtinGalois.BaseChangeLemmaOfInputs.MeanOne → ArtinGalois.SliceCentralCharacter.Coef → TestPolynomialMainTerm
end ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues

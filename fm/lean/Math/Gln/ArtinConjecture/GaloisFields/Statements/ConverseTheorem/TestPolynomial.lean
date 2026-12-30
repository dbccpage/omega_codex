import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.FamilyCount
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

def bd {m : ℕ} (π : Fin m → Form k) (u : Fin m → ℂ) : (base T).P → ℂ :=
  ∑ a, sh ((W0 T Tw n gc).dat (π a)) (u a)
def wt (i : Fam Tw) {m : ℕ} (π : Fin m → Form k) (x u : Fin m → ℂ) : ℂ :=
  g0 x u * (∏ a, ∏ b, if a ≠ b ∧ π a = π b then u a - u b else 1) * (∏ a, eps Tw i (π a) (u a))⁻¹ *
    Apm 1 (bd T Tw n gc π u)
def testPolynomial (i : Fam Tw) {m : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (Y : ℝ) : (W0 T Tw n gc).K → ℂ := fun g =>
  ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, wt T Tw n gc i π x (line 2 t) *
    cut (QuadraticExpSeries (fun p => fun h => (W0 T Tw n gc).x i p h)) (bd T Tw n gc π (line 2 t)) Y g
def Ytr (r : ℕ) (i : Fam Tw) : ℝ := (W0 T Tw n gc).X i ^ ((r : ℝ) + 6 / 5)
def GrowingLevelFilter : Filter (Fam Tw) := Filter.comap (fun i : Fam Tw => i.1) atTop
def Lhs {m : ℕ} (π : Fin m → Form k) (M : ℝ) (Ω : ConfigurationMeasure k) (x : Fin m → ℂ) : ℂ := let W := W0 T Tw n gc
  ∫ t, g0 x (line M t) * (∏ a, (W.Res (π a) : ℂ)) *
      (∏ a, ∏ b, if a ≠ b then DEz W (π a) (π b) (line M t a - line M t b) else 1) /
      Apm (-1) (∑ a, sh (W.dat (π a)) (line M t a)) * Ω.d π t ∂Ω.ν π
def Rhs {m : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) : ℂ := let W := W0 T Tw n gc
  ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, g0 x (line (-2) t) *
      (∏ a, ∏ b, if a ≠ b ∧ π a = π b then line (-2) t a - line (-2) t b else 1) * (∏ a, gam Tw (π a) (line (-2) t a)) *
      Apm 1 (∑ a, sh (W.dat (conjugateDualForm (π a))) (-line (-2) t a))

def TestPolynomialLengthBound : Prop := Ana → ∀ R r, r < R → P8 R r → Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n G η C O M₀ =>
  ∀ M (Ω : ConfigurationMeasure k), M₀ < M → M < 2 * M₀ → EpsilonIntegralIdentity T gc G R (r + 1) η C O M Ω → ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ)
    (i : Fam Tw), testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i) ∈ (W0 T Tw n gc).LenK i (3 * Ytr T Tw n gc r i)
def TestPolynomialSpectralLimit : Prop := Ana → ∀ R r, r < R → P8 R r → Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n G η C O M₀ =>
  ∀ M (Ω : ConfigurationMeasure k), M₀ < M → M < 2 * M₀ → EpsilonIntegralIdentity T gc G R (r + 1) η C O M Ω → ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ),
    Tendsto (fun i : (W0 T Tw n gc).Fam => ∑ τ : (W0 T Tw n gc).Mem i, G.m i τ *
      testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i) ((W0 T Tw n gc).ev i τ).2) (GrowingLevelFilter Tw) (𝓝 (Rhs T Tw n gc c.2.1 x))
def TestPolynomialRankZeroTerm : Prop := Ana → ∀ R r, r < R → P8 R r → Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n G η C O M₀ =>
  ∀ M (Ω : ConfigurationMeasure k), M₀ < M → M < 2 * M₀ → EpsilonIntegralIdentity T gc G R (r + 1) η C O M Ω → ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ),
    Tendsto (fun i : Fam Tw => ∫ g, testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i) g ∂(W0 T Tw n gc).μK) (GrowingLevelFilter Tw) (𝓝 0)
def TestPolynomialLowRankTerms : Prop := Ana → ∀ R r, r < R → P8 R r → Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n G η C O M₀ =>
  ∀ M (Ω : ConfigurationMeasure k), M₀ < M → M < 2 * M₀ → EpsilonIntegralIdentity T gc G R (r + 1) η C O M Ω → ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ),
    Tendsto (fun i : Fam Tw => ∑ r' ∈ Finset.Icc 1 r, G.E i r' (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i)))
      (GrowingLevelFilter Tw) (𝓝 0)
def TestPolynomialMainTerm : Prop := Ana → ∀ R r, r < R → P8 R r → Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n G η C O M₀ =>
  ∀ M (Ω : ConfigurationMeasure k), M₀ < M → M < 2 * M₀ → EpsilonIntegralIdentity T gc G R (r + 1) η C O M Ω → ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ),
    Tendsto (fun i : Fam Tw => G.E i (r + 1) (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i)))
      (GrowingLevelFilter Tw) (𝓝 (Lhs T Tw n gc c.2.1 M Ω x))
def TestPolynomialHighRankTerms : Prop := Ana → ∀ R r, r < R → P8 R r → Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n G η C O M₀ =>
  ∀ M (Ω : ConfigurationMeasure k), M₀ < M → M < 2 * M₀ → EpsilonIntegralIdentity T gc G R (r + 1) η C O M Ω → ∀ (c : Cf (base T) (r + 1)) (x : Fin c.1 → ℂ),
    Tendsto (fun i : Fam Tw => ∑ r' ∈ Finset.Ioc (r + 1) n, G.E i r' (testPolynomial T Tw n gc i c.2.1 x (Ytr T Tw n gc r i)))
      (GrowingLevelFilter Tw) (𝓝 0)

def TestPolynomialEstimateOfParts : Prop := TestPolynomialSpectralLimit → TestPolynomialRankZeroTerm → TestPolynomialLowRankTerms → TestPolynomialMainTerm → ArtinGalois.BaseChangeLemmaOfInputs.TestPolynomialEstimate
end ArtinGalois.AutomorphicHeckeAnalysis

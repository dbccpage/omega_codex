import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GlobalStatements
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AsaiFamilyMasses
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places
def DEz {B : Base} (W : TowerWithFamilies B) (π π' : B.Form) : ℂ → ℂ := if h : ∃ G, IsEntireRankinSelbergExtension W π π' G then h.choose else 0
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)
def g0 {m : ℕ} (x u : Fin m → ℂ) : ℂ := (∏ a, ∏ b, if a ≤ b then u a + u b else 1) * exp (∑ a, (u a ^ 2 + x a * u a))
def InductionStepIdentity {m : ℕ} (π : Fin m → Form k) (M : ℝ) (Ω : ConfigurationMeasure k) : Prop := let W := W0 T Tw n gc
  ∀ x : Fin m → ℂ, ∫ t, g0 x (line M t) * (∏ a, (W.Res (π a) : ℂ)) *
      (∏ a, ∏ b, if a ≠ b then DEz W (π a) (π b) (line M t a - line M t b) else 1) /
      Apm (-1) (∑ a, sh (W.dat (π a)) (line M t a)) * Ω.d π t ∂Ω.ν π =
    ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ t, g0 x (line (-2) t) *
      (∏ a, ∏ b, if a ≠ b ∧ π a = π b then line (-2) t a - line (-2) t b else 1) * (∏ a, gam Tw (π a) (line (-2) t a)) *
      Apm 1 (∑ a, sh (W.dat (conjugateDualForm (π a))) (-line (-2) t a))
def Fr (R : ℕ) (P : ∀ (k : Fld) [NumberField k] [IsCMField k] (k' L K : Fld) [NumberField K] [NumberField L]
    (hS : Setting k k' L K) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (Tw : Tower2 k) (n : ℕ), GeometricSideData Tw n → (η C O M₀ : ℝ) → Prop) : Prop :=
  ForallTwistData fun k _ _ k' L K _ _ hS T gc => ∀ η > (0 : ℝ), ∀ C : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ O : ℝ, ∃ M₁ : ℝ, ∀ M₀ ≥ M₁, ∃ g₀ : ℕ,
    ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → g₀ ≤ Tw.Gap → (∀ e₀, ∃ i : Fam Tw, e₀ ≤ i.1) → ∀ G : GeometricSideData Tw n, Split T gc G O M₀ →
    (∀ M, M₀ < M → M < 2 * M₀ → ∃ Ω : ConfigurationMeasure k, ∀ r' ∈ Finset.Icc 1 R, EpsilonIntegralIdentity T gc G R r' η C O M Ω) → P k k' L K hS T gc Tw n G η C O M₀
def E3 (R r : ℕ) : Prop := Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n G η C O M₀ => ∀ M (Ω : ConfigurationMeasure k), M₀ < M → M < 2 * M₀ →
  EpsilonIntegralIdentity T gc G R r η C O M Ω → ∀ c : Cf (base T) r, InductionStepIdentity T Tw n gc c.2.1 M Ω
def C3 (R r : ℕ) : Prop := Fr R fun k _ _ _ _ _ _ _ _ T gc Tw n _ _ _ _ M₀ => ∀ M < 2 * M₀, ∃ A A' : ℝ, ∀ π : Form k,
  π.out.1.n = r → ∃ g, IsCompletedContinuation T Tw n gc π (2 * M₀) g ∧ ∀ u : ℂ, -1 ≤ u.re → u.re ≤ M →
    ‖g u‖ ≤ A * ((base T).cond π * (1 + ‖u‖)) ^ A'
def AsaiGrowthBoundOfRank (r : ℕ) : Prop := ForallTwistData fun _ _ _ _ _ _ _ _ _ T gc => ∃ C, ∀ Tw n, AsaiGrowthBound (W0 T Tw n gc) r C
def InductionStepIdentityOfRank : Prop := Ana → ∀ R r, r < R → P8 R r → E3 R (r + 1)
def S3 : Prop := Ana → ∀ R r, 1 ≤ r → r ≤ R → E3 R r → C3 R r
def S3a : Prop := Ana → ∀ R r, r < R → AsaiGrowthBoundOfRank r → C3 R (r + 1) → AsaiGrowthBoundOfRank (r + 1)
def S4 : Prop := Ana → ∀ R r, r < R → P8 R r → E3 R (r + 1) → C3 R (r + 1) → AsaiGrowthBoundOfRank (r + 1) → P8 R (r + 1)
theorem p8step_of (a : InductionStepIdentityOfRank) (b : S3) (c : S3a) (d : S4) : P8step := fun A R r h p =>
  have e := a A R r h p
  have f := b A R (r + 1) (by omega) h e
  d A R r h p e f (c A R r h (fun k _ _ k' L K _ _ hS T gc hb => (p k k' L K hS T gc hb).1) f)
end ArtinGalois.AsaiFamilyMasses

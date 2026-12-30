import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.TorusBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

open GeneralLinearForms.JacquetFunctionals

def RadicalIntegralFunctional : Prop := ∀ μ : Measure ℝ, IsSelfDualMeasure μ → ∀ (n₁ n₂ : ℕ) (L₁ L₂ : List CharacterEntry), L₁.length = n₁ → L₂.length = n₂ → ∀ e₁ e₂ : ℕ → ℝ, TorusBoundWithoutRootDecay μ n₁ L₁ e₁ → TorusBoundWithoutRootDecay μ n₂ L₂ e₂ → (∀ a b, a < b → b < n₁ → e₁ a < e₁ b) → (∀ a b, a < b → b < n₂ → e₂ a < e₂ b) → (∀ a b, a < n₁ → b < n₂ → e₂ b < e₁ a) →
  (∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂), Integrable (fun v => BlockJacquetFunctional μ L₁ L₂ f (lo v * blockSwap₃ n₁ n₂) * ek (-lowerLeftEntry v)) (muM μ n₂ n₁)) ∧
  ∃ J : (GL (Fin (n₁ + n₂)) ℝ → ℂ) →ₗ[ℂ] ℂ, (∀ f ∈ NormalisedPrincipalSeries (L₁ ++ L₂), J f = ConcatenatedJacquetIntegral μ L₁ L₂ f) ∧ Ctk (NormalisedPrincipalSeries (L₁ ++ L₂)) J ∧ ∀ f ∈ NormalisedPrincipalSeries (L₁ ++ L₂), ∀ y, Uni y → J (fun x => f (x * y)) = ek (1 * sup 0 y) * J f
def JacquetFunctionalNonzero : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (c : 𝕜), IsSelfDualMeasure μ → c ≠ 0 → ∀ L : List CharacterEntry, L.length = n → ∃ f ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) L, lam μ c L f ≠ 0
def ExistsInducedFunctionOnOpenCell : Prop := ∀ (n₁ n₂ : ℕ) (L₁ L₂ : List CharacterEntry), L₁.length = n₁ → L₂.length = n₂ → ∀ φ₁ ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁) L₁, ∀ φ₂ ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₂) L₂, ∀ ρ : (Fin n₂ → Fin n₁ → ℝ) → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ → HasCompactSupport ρ → ∃ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂),
  ∀ (m₁ : GL (Fin n₁) ℝ) (m₂ : GL (Fin n₂) ℝ) v, f (bl m₁ m₂ * lo v * blockSwap₃ n₁ n₂) = φ₁ m₁ * φ₂ m₂ * mp m₁.val.det ((n₂ : ℂ) / 2) * mp m₂.val.det (-(n₁ : ℂ) / 2) * ρ v
def TorusBoundForAppend : Prop := ∀ μ : Measure ℝ, IsSelfDualMeasure μ → ∀ (n₁ n₂ : ℕ) (L₁ L₂ : List CharacterEntry), L₁.length = n₁ → L₂.length = n₂ → ∀ e₁ e₂ : ℕ → ℝ, TorusBoundWithoutRootDecay μ n₁ L₁ e₁ → TorusBoundWithoutRootDecay μ n₂ L₂ e₂ → (∀ a b, a < b → b < n₁ → e₁ a < e₁ b) → (∀ a b, a < b → b < n₂ → e₂ a < e₂ b) → (∀ a b, a < n₁ → b < n₂ → e₂ b < e₁ a) →
  TorusBoundWithoutRootDecay μ (n₁ + n₂) (L₁ ++ L₂) (ap n₂ e₂ e₁)
def TorusBoundForBlockLists : Prop := ∀ μ : Measure ℝ, IsSelfDualMeasure μ → ∀ (n : ℕ) (L : List (ℤ × ℂ)) (δ : ℝ), 0 < δ → n = 2 * L.length → (∀ x ∈ L, |x.2.re| < δ) → L.Pairwise (fun x y => y.2.re < x.2.re) → ∃ e : ℕ → ℝ, (∀ k, |e k| < δ) ∧ TpB μ n (bL L) e

end GeneralLinearForms.ArchimedeanRankinSelberg

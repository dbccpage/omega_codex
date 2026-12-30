import Mathlib
open Filter Topology MeasureTheory
noncomputable section
namespace IsobaricSumTheory
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type}
def FT (μ : ι → ℂ → E →L[ℂ] ℂ) (U : Set ℂ) : Prop := ∀ t₀ ∈ U, ∃ (S : ℂ → E →L[ℂ] E) (V : Submodule ℂ E),
  FiniteDimensional ℂ V ∧ AnalyticAt ℂ S t₀ ∧ ‖S t₀‖ < 1 ∧ ∀ᶠ t in 𝓝 t₀, ∀ ψ, (∀ i, μ i t ψ = 0) → ψ - S t ψ ∈ V
def Q : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (ι : Type) (μ : ι → ℂ → E →L[ℂ] ℂ)
  (U V : Set ℂ), IsOpen U → IsPreconnected U → (∀ i, AnalyticOnNhd ℂ (μ i) U) → FT μ U → IsOpen V → V.Nonempty → V ⊆ U →
  (∀ t ∈ V, ∃ ψ ≠ 0, ∀ i, μ i t ψ = 0) → ∀ t ∈ U, ∃ ψ ≠ 0, ∀ i, μ i t ψ = 0
def Q' : Prop := ∀ (E W : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W] (ι : Type) (μ : ι → ℂ → (W →L[ℂ] E) →L[ℂ] ℂ) (U V : Set ℂ), IsOpen U → IsPreconnected U →
  (∀ i, AnalyticOnNhd ℂ (μ i) U) → FT μ U → IsOpen V → V.Nonempty → V ⊆ U →
  (∀ t ∈ V, ∃ ψ : W →L[ℂ] E, Function.Injective ψ ∧ ∀ i, μ i t ψ = 0) → ∀ t₀ ∈ U,
  ∃ (ψ : ℂ → W →L[ℂ] E) (B : ℂ → W →L[ℂ] W), ContinuousAt ψ t₀ ∧ Function.Injective (ψ t₀) ∧
    ∀ᶠ t in 𝓝[≠] t₀, Function.Bijective (B t) ∧ ∀ i, μ i t (ψ t ∘L B t) = 0
def BrauerNesbitt₂ : Prop := ∀ (B M M' X : Type) [Ring B] [Algebra ℂ B] [AddCommGroup M] [Module ℂ M] [Module B M] [IsScalarTower ℂ B M]
  [AddCommGroup M'] [Module ℂ M'] [Module B M'] [IsScalarTower ℂ B M'] [AddCommGroup X] [Module B X]
  [FiniteDimensional ℂ M] [FiniteDimensional ℂ M'] [IsSimpleModule B X],
  (∀ b : B, LinearMap.det (Algebra.lsmul ℂ ℂ M b) = LinearMap.det (Algebra.lsmul ℂ ℂ M' b)) →
  (∃ (Y : Submodule B M) (p : Y →ₗ[B] X), Function.Surjective p) → ∃ (Y : Submodule B M') (p : Y →ₗ[B] X), Function.Surjective p
end IsobaricSumTheory
end

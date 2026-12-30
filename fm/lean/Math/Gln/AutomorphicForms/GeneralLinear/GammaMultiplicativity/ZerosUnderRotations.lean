import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.QuotientRationality

open Complex Polynomial Filter
open scoped Topology

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity

def ZerosUnderRotationsCoprime : Prop := ∀ (P Q : ℂ[X]) (G₁ G₂ : ℂ → ℂ) (q : ℝ) (Z : Set ℂ), 1 < q → IsCoprime P Q → Differentiable ℂ G₁ → Differentiable ℂ G₂ →
  G₁ ≠ 0 → G₂ ≠ 0 → Z.Infinite → (∀ ζ ∈ Z, ‖ζ‖ = 1) →
  (∀ ζ ∈ Z, ∃ (j : ℂ → ℂ) (c b : ℂ), c ≠ 0 ∧ ∀ s : ℂ, P.eval (ζ * (q : ℂ) ^ (-s)) * j s * G₂ s = c * exp (b * s) * Q.eval (ζ * (q : ℂ) ^ (-s)) * G₁ s) →
  (∀ ζ ∈ Z, ∃ (j : ℂ → ℂ) (c b : ℂ), c ≠ 0 ∧ ∀ s : ℂ, P.eval (ζ * (q : ℂ) ^ (-s)) * G₂ s = c * exp (b * s) * j s * Q.eval (ζ * (q : ℂ) ^ (-s)) * G₁ s) →
  ∀ z ≠ 0, P.eval z ≠ 0 ∧ Q.eval z ≠ 0
def ZerosUnderRotationsNonzero : Prop := ∀ (P Q : ℂ[X]) (G₁ G₂ : ℂ → ℂ) (q : ℝ) (Z : Set ℂ), 1 < q → P ≠ 0 → Q ≠ 0 → Differentiable ℂ G₁ → Differentiable ℂ G₂ →
  G₁ ≠ 0 → G₂ ≠ 0 → Z.Infinite → (∀ ζ ∈ Z, ‖ζ‖ = 1) →
  (∀ ζ ∈ Z, ∃ (j : ℂ → ℂ) (c b : ℂ), Differentiable ℂ j ∧ c ≠ 0 ∧ ∀ s : ℂ, P.eval (ζ * (q : ℂ) ^ (-s)) * j s * G₂ s = c * exp (b * s) * Q.eval (ζ * (q : ℂ) ^ (-s)) * G₁ s) →
  (∀ ζ ∈ Z, ∃ (j : ℂ → ℂ) (c b : ℂ), Differentiable ℂ j ∧ c ≠ 0 ∧ ∀ s : ℂ, P.eval (ζ * (q : ℂ) ^ (-s)) * G₂ s = c * exp (b * s) * j s * Q.eval (ζ * (q : ℂ) ^ (-s)) * G₁ s) →
  ∀ z ≠ 0, P.rootMultiplicity z = Q.rootMultiplicity z

end GeneralLinearForms.GammaMultiplicativity

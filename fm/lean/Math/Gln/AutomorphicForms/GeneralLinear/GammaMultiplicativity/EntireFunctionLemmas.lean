import Mathlib

open Complex Polynomial Filter
open scoped Topology

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity

def EntirePolynomialGrowthIsPolynomial : Prop := ∀ (f : ℂ → ℂ) (b : ℕ) (C : ℝ), Differentiable ℂ f → (∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ b) → ∃ P : ℂ[X], ∀ x, f x = P.eval x
def PolynomialGrowthLaurentPolynomial : Prop := ∀ (f : ℂ → ℂ) (a b : ℕ) (C r : ℝ), DifferentiableOn ℂ f {0}ᶜ → 0 < r → (∀ x, x ≠ 0 → ‖x‖ < r → ‖f x‖ * ‖x‖ ^ a ≤ C) →
  (∀ x, r⁻¹ < ‖x‖ → ‖f x‖ ≤ C * ‖x‖ ^ b) → ∃ (P : ℂ[X]) (N : ℕ), ∀ x ≠ 0, x ^ N * f x = P.eval x
def St_per : Prop := ∀ (F : ℂ → ℂ) (q : ℝ), 1 < q → Differentiable ℂ F → (∀ s, F (s + 2 * Real.pi * I / Real.log q) = F s) →
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {0}ᶜ ∧ ∀ s, F s = f ((q : ℂ) ^ (-s))
def St_div : Prop := ∀ u w : ℂ → ℂ, Differentiable ℂ u → Differentiable ℂ w → w ≠ 0 → (∀ s, analyticOrderAt w s ≤ analyticOrderAt u s) →
  ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ s, u s = E s * w s

end GeneralLinearForms.GammaMultiplicativity

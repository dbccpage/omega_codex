import Mathlib

open UpperHalfPlane CongruenceSubgroup Laplacian
open scoped MatrixGroups ContDiff

namespace Quarter

structure IsMaassForm (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z | 0 < z.im}
  automorphic : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1 : ℤ) * f z
  bounded : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C
  cuspidal : ∀ (γ : SL(2, ℤ)) (z : ℍ), ∫ x in (0 : ℝ)..N, f (γ • (x +ᵥ z)) = 0
  eigenvalue : ∀ z : ℍ, -(z.im : ℂ) ^ 2 * Δ (f ∘ ofComplex) (z : ℂ) = f z / 4

noncomputable def maassHecke {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (√n : ℂ)⁻¹ * ∑ ad ∈ n.divisorsAntidiagonal, χ ad.1 *
    ∑ b ∈ Finset.range ad.2, f (ofComplex ((ad.1 * z + b) / ad.2))

def EigenvaluesAreAlgebraic : Prop :=
  ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (a : ℕ → ℂ), 0 < N → IsMaassForm N χ f →
    f ≠ 0 → (∀ n, 0 < n → maassHecke χ n f = a n • f) → ∀ n, 0 < n → IsAlgebraic ℚ (a n)

end Quarter

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Basic

namespace FiniteCoverTheory.Converse.Directions
open Matrix

variable {s : ℕ} (b : ℂ → Fin s → ℝ) (m J : ℕ) (step e : ℂ) (C : ℝ) (W : Matrix (Fin s) (Fin s) ℝ) (c : Fin s → ℝ) (S : Finset (Fin s))

structure Bounded : Prop where
  det : W.det ≠ 0
  le (p i) : |W p i| ≤ C
  inv_le (i p) : |W⁻¹ i p| ≤ C
  const_le (p) : |c p| ≤ C

structure Frame : Prop extends Bounded C W c where
  bound (p) : ∀ i < J, ∀ t, ‖t‖ ≤ 1 → |W p ⬝ᵥ b (i * step + t)| ≤ C
  flat : ∀ p ∈ S, ∃ i < J, ∀ t, ‖t‖ ≤ 1 → |W p ⬝ᵥ b (i * step + t)| ≤ C * |(t / e).re| ^ (m + 1)
  const : S = .univ ∨ (∀ p ∉ S, c p = 0) ∧ ∀ t, c ᵥ* W ⬝ᵥ b t = 1

end FiniteCoverTheory.Converse.Directions

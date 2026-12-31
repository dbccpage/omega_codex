import Mathlib

namespace PadicSections
namespace G

def ParsevalBoundedCoefficients : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] (f : G → ℤ) (B : ℝ),
    (∀ ψ : AddChar G ℂ, ψ ≠ 1 → ‖∑ x, (f x : ℂ) * ψ x‖ ≤ B) →
    (∑ x, ((f x : ℝ)) ^ 2) ≤ (∑ x, (f x : ℝ)) ^ 2 / Fintype.card G + B ^ 2

def ParsevalTowerQuadraticBound : Prop :=
  ∀ (l : ℕ) [NeZero l] (M : ℤ) (D Q : ℝ), 0 ≤ D → 0 ≤ Q →
    ∀ f : (s : ℕ) → (Fin s → ZMod l) → ℤ,
    (∀ s, ∑ x, f s x = M - s - 1) →
    (∀ s (ψ : AddChar (Fin s → ZMod l) ℂ), ψ ≠ 1 →
      ‖∑ x, (f s x : ℂ) * ψ x‖ ≤ (D + s) * Real.sqrt Q) →
    ∃ C : ℝ, ∀ s : ℕ, (∑ x, ((f s x : ℝ)) ^ 2) + s ≤ C * ((s : ℝ) + 1) ^ 2

def ParsevalTowerBoundOfParseval : Prop := ParsevalBoundedCoefficients → ParsevalTowerQuadraticBound

theorem parsevalTowerQuadraticBound_of_parts (h1 : ParsevalBoundedCoefficients) (h2 : ParsevalTowerBoundOfParseval) : ParsevalTowerQuadraticBound :=
  h2 h1

end G
end PadicSections

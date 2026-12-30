import Mathlib

open NumberField
noncomputable section
namespace MumfordTateTateForms.LU

def Fr {R O : Type} [CommRing R] [CommRing O] (q : ℕ) (ρ : R →+* O) : Prop := ρ q = 0 ∧ (∃ j, ρ j = 1 ∧ ∀ a, ρ a = 0 → (q : R) ∣ j * a) ∧
  ∃ (n : ℕ) (b : Fin n → O), (∀ y, ∃ a : Fin n → R, y = ∑ i, ρ (a i) * b i) ∧ ∀ a : Fin n → R, ∑ i, ρ (a i) * b i = 0 → ∀ i, ρ (a i) = 0
variable {p : ℕ} [Fact p.Prime]
structure Red (k : IntermediateField ℚ_[p] ℂ_[p]) (r : ℕ) (V : Subring ℂ_[p]) {O : Type} [CommRing O] (π : V →+* O) : Prop where
  fin : FiniteDimensional ℚ_[p] k
  pos : 0 < r
  mem : ∀ x, x ∈ V ↔ x ∈ k ∧ ‖x‖ ≤ 1
  surj : Function.Surjective π
  ker : ∀ x, π x = 0 ↔ ‖x.1‖ ≤ ((p : ℝ) ^ r)⁻¹

end MumfordTateTateForms.LU

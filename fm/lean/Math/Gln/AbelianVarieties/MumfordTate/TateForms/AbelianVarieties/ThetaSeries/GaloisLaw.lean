import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

def ThetaGaloisLaw (Ω : Mat ℂ g) (Rel : (ℂ ≃+* ℂ) → ℕ → Mat ℤ (g + g) → Prop) : Prop :=
  ∃ (F : IntermediateField ℚ ℂ) (c : ℂ), FiniteDimensional ℚ F ∧ c ≠ 0 ∧ ∀ σ : ℂ ≃+* ℂ,
    (∀ z ∈ F, σ z = z) → ∀ N : ℕ, N ≠ 0 → ∃ U χ, Conj σ N (c • thetaConstantWithChar Ω) (c • thetaConstantWithChar Ω) U χ ∧
      (∀ i j, (32 : ℤ) ∣ (U - 1) i j) ∧ Rel σ N U

end MumfordTateTateForms

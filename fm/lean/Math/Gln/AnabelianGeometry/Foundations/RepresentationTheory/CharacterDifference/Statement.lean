import Mathlib

namespace PadicSections
namespace G

def UnimodularCharacterDifference : Prop :=
  ∀ (Γ : Type) [Group Γ] [Finite Γ] (n₁ n₂ : ℕ)
    (r₁ : Γ →* Matrix.GeneralLinearGroup (Fin n₁) ℂ)
    (r₂ : Γ →* Matrix.GeneralLinearGroup (Fin n₂) ℂ) (Th : Γ → ℂ),
    (∀ g, Th g = Matrix.trace (r₁ g : Matrix (Fin n₁) (Fin n₁) ℂ) -
      Matrix.trace (r₂ g : Matrix (Fin n₂) (Fin n₂) ℂ)) →
    (∀ g, ‖Th g‖ = 1) → Th 1 = 1 →
      ∃ χ : Γ →* ℂˣ, ∀ g, Th g = (χ g : ℂ)

end G
end PadicSections

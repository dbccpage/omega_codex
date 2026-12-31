import Mathlib

namespace PadicSections

def LinearFormDualityZMod : Prop :=
  ∀ (n s t : ℕ), n ≠ 0 → ∀ (L : Fin t → Fin s → ZMod n) (ℓ : Fin s → ZMod n),
    (∀ φ : Fin s → ZMod n, (∀ i, ∑ j, L i j * φ j = 0) → ∑ j, ℓ j * φ j = 0) →
    ∃ c : Fin t → ZMod n, ∀ j, ℓ j = ∑ i, c i * L i j

end PadicSections

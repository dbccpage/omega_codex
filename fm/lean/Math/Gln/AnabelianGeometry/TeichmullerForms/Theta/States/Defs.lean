import Mathlib

set_option autoImplicit false

open Filter

namespace MainClauses.AnabelianReciprocity.Forms.Theta

def IsDiffuse (K : Type*) {E : Type*} [NormedField K] [NormedAddCommGroup E] [NormedSpace K E]
    (S : Set E) : Prop :=
  S.Nonempty ∧ ∃ C : ℝ, ∀ y ∈ S, ∀ (ξ : E →ₗ[K] K) (v : E), 1 ≤ ‖v‖ →
    ∃ z ∈ S, ‖z - y‖ ≤ C * ‖v‖ ∧ ‖ξ v‖ ≤ ‖ξ (z - y)‖

def IsLimitOfTranslates {E : Type*} [Add E] (Z S : Set E) : Prop :=
  ∃ t : ℕ → E, ∀ y, ∀ᶠ i in atTop, (t i + y ∈ S ↔ y ∈ Z)

end MainClauses.AnabelianReciprocity.Forms.Theta

import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Covers

def HasCentralLifts (p : ℕ) {G : Type} [Group G] (𝓕 : Filter G) : Prop :=
  ∀ (E Q : Type) [Group E] [Group Q] [Finite E] (π : E →* Q) (ρ : G →* Q), Function.Surjective π →
    π.ker ≤ Subgroup.center E → Nat.card π.ker = p → (∀ᶠ σ in 𝓕, ρ σ = 1) →
    ∃ ρ' : G →* E, π.comp ρ' = ρ ∧ ∀ᶠ σ in 𝓕, ρ' σ = 1

def HeisenbergQuotientStep : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] (𝓕 : Filter G) (n : ℕ), 5 ≤ p → 0 < n →
    HasCentralLifts p 𝓕 →
    (∃ χ : G →* Multiplicative (Fin 4 → ZMod p), Function.Surjective χ ∧ ∀ᶠ σ in 𝓕, χ σ = 1) →
    ∃ (H : Type) (_ : Group H) (ρ : G →* H) (c : H), Nat.card H = p ^ (5 * n) ∧ orderOf c = p ∧
      Function.Surjective ρ ∧ (∀ᶠ σ in 𝓕, ρ σ = 1) ∧
      (∀ φ : MulAut G, Filter.Tendsto φ 𝓕 𝓕 →
        (∀ χ : G →* Multiplicative (ZMod p), (∀ᶠ σ in 𝓕, χ σ = 1) → ∀ σ, χ (φ σ) = χ σ) →
        ∀ σ, ρ ((φ ^ p ^ n) σ) = ρ σ) ∧
      ∀ (E V : Type) [Field E] [CharZero E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
        (r : Representation E H V), r c ≠ 1 → p ^ (2 * n) ≤ Module.finrank E V

end MainClauses.AnabelianReciprocity.PadicSection.Covers

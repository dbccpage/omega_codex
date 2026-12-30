import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

def KosHull : Prop :=
  ∀ (n : ℕ) (lam ν : Fin n → ℤ),
    (∀ σ : Equiv.Perm (Fin n), (∀ m : Fin n, ∑ k ∈ Finset.Iic m, ν (σ k) ≤ ∑ k ∈ Finset.Iic m, lam k) ∧
      ∑ k, ν (σ k) = ∑ k, lam k) →
    ∀ (ξ : Fin n → ℤ) (σ : Equiv.Perm (Fin n)), Antitone (ξ ∘ σ) → ∑ k, ξ k * ν k ≤ ∑ k, ξ (σ k) * lam k

end ArtinAllFieldsProofs.P3_11

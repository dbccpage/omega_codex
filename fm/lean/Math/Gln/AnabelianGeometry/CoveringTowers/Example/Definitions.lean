import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Example

open Matrix

variable {E : Type} [Group E] [TopologicalSpace E] {p n : ℕ}

structure IsHomologyMod (h : E →ₜ* Multiplicative (Fin n → ZMod p)) : Prop where
  surjective : Function.Surjective h
  universal : ∀ (f : E →ₜ* Multiplicative (ZMod p)) (x : E), h x = 1 → f x = 1

variable (p n) in
def HasVanishingCycles (Δ : Subgroup E) [Δ.Normal] : Prop :=
  ∃ h : Δ →ₜ* Multiplicative (Fin n → ZMod p), IsHomologyMod h ∧
    ∀ i, ∃ (e : E) (a : Fin n → ZMod p), (∀ j, a j = 0 ↔ j = i) ∧
      ∀ x, (h (MulAut.conjNormal e x)).toAdd = (h x).toAdd + Pi.single i (a ⬝ᵥ (h x).toAdd)

def FullImageStep : Prop :=
  ∀ (p g n : ℕ) [Fact p.Prime] (G : ProfiniteGrp.{0})
    (r : G →ₜ* Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ_[p]) (v : Fin n → Fin g ⊕ Fin g → ZMod p),
    2 ≤ g → 5 ≤ p → (∀ γ, ∃ m : ℤ_[p], r γ * J (Fin g) ℤ_[p] * (r γ)ᵀ = m • J (Fin g) ℤ_[p]) →
    Submodule.span (ZMod p) (Set.range v) = ⊤ → Pairwise (fun i j => v i ⬝ᵥ J (Fin g) (ZMod p) *ᵥ v j ≠ 0) →
    (∀ i, ∃ (γ : G) (c : ZMod p), c ≠ 0 ∧
      (r γ).map PadicInt.toZMod = 1 + c • vecMulVec (v i) (J (Fin g) (ZMod p) *ᵥ v i)) →
    ∀ A ∈ symplecticGroup (Fin g) ℤ_[p], ∃ γ, r γ = A

end MainClauses.AnabelianReciprocity.Tower.Example

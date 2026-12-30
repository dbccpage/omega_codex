import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace CyclicCharacterOrthogonality

open BigOperators Finset

theorem faithful (E : Type) [Field E] [IsAlgClosed E] [CharZero E]
    (C : Type) [Group C] [Finite C] [IsCyclic C] :
    ∃ η : C →* Eˣ, Function.Injective η := by
  classical
  have hn : Nat.card C ≠ 0 := Nat.card_pos.ne'
  have : NeZero (Nat.card C) := ⟨hn⟩
  have : NeZero ((Nat.card C : ℕ) : E) := ⟨by exact_mod_cast hn⟩
  have hcard : Nat.card C = Nat.card (rootsOfUnity (Nat.card C) E) :=
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity E (Nat.card C)).symm
  let e : C ≃* rootsOfUnity (Nat.card C) E := mulEquivOfCyclicCardEq hcard
  exact ⟨(rootsOfUnity (Nat.card C) E).subtype.comp e.toMonoidHom,
    Subtype.val_injective.comp e.injective⟩

theorem orth {E : Type} [Field E] {C : Type} [Group C] [Finite C] [DecidableEq C] (η : C →* Eˣ)
    (hη : Function.Injective η) (a b : C) :
    ∑ k ∈ range (Nat.card C), (((η a)⁻¹ ^ k : Eˣ) : E) * (((η b) ^ k : Eˣ) : E) =
      if b = a then (Nat.card C : E) else 0 := by
  have hterm : ∀ k : ℕ, (((η a)⁻¹ ^ k : Eˣ) : E) * (((η b) ^ k : Eˣ) : E) =
      ((η (a⁻¹ * b) : Eˣ) : E) ^ k := by
    intro k
    rw [← Units.val_mul, ← mul_pow, map_mul, map_inv, Units.val_pow_eq_pow_val]
  simp only [hterm]
  split_ifs with h
  · subst h
    simp
  · have hu : ((η (a⁻¹ * b) : Eˣ) : E) ≠ 1 := by
      intro h1
      apply h
      have : η (a⁻¹ * b) = 1 := Units.val_eq_one.mp h1
      rw [← map_one η] at this
      have := hη this
      rw [inv_mul_eq_one] at this
      exact this.symm
    rw [geom_sum_eq hu, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one,
      Units.val_one, sub_self, zero_div]

end CyclicCharacterOrthogonality
end G
end PadicSections

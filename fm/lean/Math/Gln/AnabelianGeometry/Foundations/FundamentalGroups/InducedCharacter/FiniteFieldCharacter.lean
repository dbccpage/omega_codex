import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace FiniteFieldInjectiveCharacter

theorem exists_injective_character_eq_rootOfUnity {Fb : Type} [Field Fb] [Finite Fb] (r : ℕ) (hr : r ∣ Nat.card Fbˣ) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ r) :
    ∃ (om : Fbˣ →* ℂˣ) (u : Fbˣ), Function.Injective om ∧ ((om u : ℂˣ) : ℂ) = ζ := by
  set M := Nat.card Fbˣ with hM
  have hM0 : M ≠ 0 := Nat.card_pos.ne'
  haveI : NeZero M := ⟨hM0⟩
  have hcard : Nat.card Fbˣ = Nat.card (rootsOfUnity M ℂ) := by
    rw [Complex.card_rootsOfUnity]
  let e : Fbˣ ≃* rootsOfUnity M ℂ := mulEquivOfCyclicCardEq hcard
  have hζM : ζ ^ M = 1 := (hζ.pow_eq_one_iff_dvd M).2 hr
  let ζu : ℂˣ := Units.mk0 ζ (by
    intro h; rw [h, zero_pow hM0] at hζM; exact zero_ne_one hζM)
  have hmem : ζu ∈ rootsOfUnity M ℂ := by
    rw [mem_rootsOfUnity]; ext; simp [ζu, hζM]
  refine ⟨(rootsOfUnity M ℂ).subtype.comp e.toMonoidHom, e.symm ⟨ζu, hmem⟩, ?_, ?_⟩
  · intro a b h
    exact e.injective (Subtype.val_injective h)
  · simp [ζu]

end FiniteFieldInjectiveCharacter
end G
end PadicSections

end

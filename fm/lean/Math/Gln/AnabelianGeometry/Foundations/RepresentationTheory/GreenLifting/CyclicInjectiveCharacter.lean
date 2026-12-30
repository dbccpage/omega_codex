import Mathlib

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

theorem exists_character_eq_pow_of_injective {R : Type} [CommGroup R] [Finite R] [IsCyclic R] (ψ φ : R →* ℂˣ)
    (hψ : Function.Injective ψ) : ∃ j : ℕ, ∀ g, φ g = ψ g ^ j := by
  obtain ⟨z, hz⟩ := IsCyclic.exists_generator (α := R)
  have hn : 0 < orderOf z := orderOf_pos z
  have : NeZero (orderOf z) := ⟨hn.ne'⟩
  have hp : IsPrimitiveRoot ((ψ z : ℂˣ) : ℂ) (orderOf z) := by
    rw [IsPrimitiveRoot.coe_units_iff, ← orderOf_injective ψ hψ z]
    exact IsPrimitiveRoot.orderOf _
  have h1 : ((φ z : ℂˣ) : ℂ) ^ orderOf z = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  obtain ⟨j, -, hj⟩ := hp.eq_pow_of_pow_eq_one h1
  have hj' : ψ z ^ j = φ z := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hj)
  refine ⟨j, fun g => ?_⟩
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hz g)
  rw [map_zpow, map_zpow, ← hj']
  simp only [← zpow_natCast, ← zpow_mul]
  rw [mul_comm]

theorem exists_injective_character_of_isCyclic (R : Type) [Group R] [Finite R] [IsCyclic R] :
    ∃ ψ : R →* ℂˣ, Function.Injective ψ := by
  have hpos : 0 < Nat.card R := Nat.card_pos
  have : NeZero (Nat.card R) := ⟨hpos.ne'⟩
  have : IsCyclic (rootsOfUnity (Nat.card R) ℂ) := inferInstance
  let e : R ≃* rootsOfUnity (Nat.card R) ℂ :=
    mulEquivOfCyclicCardEq (Complex.card_rootsOfUnity (Nat.card R)).symm
  exact ⟨(rootsOfUnity (Nat.card R) ℂ).subtype.comp e.toMonoidHom,
    Subtype.val_injective.comp e.injective⟩

end GreenBrauerCharacters
end G
end PadicSections

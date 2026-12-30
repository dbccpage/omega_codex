import Mathlib

noncomputable section
namespace GroupIndex
open scoped Classical

variable {G : Type} [CommGroup G] [Finite G]

scoped instance fintypeCharacters : Fintype (G →* ℂˣ) := Fintype.ofFinite _

theorem sum_character_apply (g : G) : ∑ ψ : G →* ℂˣ, ((ψ g : ℂˣ) : ℂ) = if g = 1 then (Nat.card G : ℂ) else 0 := by
  have : NeZero (Monoid.exponent G : ℂ) := ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  split_ifs with h
  · subst h
    rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ]
    simp [Nat.card_eq_fintype_card]
  · refine sum_hom_units_eq_zero ((Units.coeHom ℂ).comp (MonoidHom.eval g)) ?_
    obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ h
    intro h1
    exact hψ (Units.ext (by simpa using DFunLike.congr_fun h1 ψ))

theorem sum_character_inv_mul (g x : G) :
    ∑ ψ : G →* ℂˣ, ((ψ g⁻¹ : ℂˣ) : ℂ) * ((ψ x : ℂˣ) : ℂ) = if x = g then (Nat.card G : ℂ) else 0 := by
  have h : ∀ ψ : G →* ℂˣ, ((ψ g⁻¹ : ℂˣ) : ℂ) * ((ψ x : ℂˣ) : ℂ) = ((ψ (g⁻¹ * x) : ℂˣ) : ℂ) := by simp
  simp only [h, sum_character_apply, inv_mul_eq_one, eq_comm]

theorem norm_character_apply {G : Type} [Group G] [Finite G] (ψ : G →* ℂˣ) (g : G) : ‖((ψ g : ℂˣ) : ℂ)‖ = 1 :=
  (((Units.coeHom ℂ).comp ψ).isOfFinOrder (isOfFinOrder_of_finite g)).norm_eq_one

end GroupIndex

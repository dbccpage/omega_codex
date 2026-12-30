import Mathlib

namespace PadicSections
namespace G

theorem zpowers_eq_map_conj {Q : Type} [Group Q] [Finite Q] (x y s t : Q)
    (h1 : s⁻¹ * y * s ∈ Subgroup.zpowers x) (h2 : t⁻¹ * x * t ∈ Subgroup.zpowers y) :
    Subgroup.zpowers y = (Subgroup.zpowers x).map (MulAut.conj s).toMonoidHom := by
  have hle : ∀ (a b c : Q), c⁻¹ * b * c ∈ Subgroup.zpowers a →
      Subgroup.zpowers b ≤ (Subgroup.zpowers a).map (MulAut.conj c).toMonoidHom := by
    intro a b c h
    rw [Subgroup.zpowers_le]
    refine ⟨c⁻¹ * b * c, h, ?_⟩
    simp [mul_assoc]
  have hcard : ∀ (a c : Q), Nat.card ((Subgroup.zpowers a).map (MulAut.conj c).toMonoidHom) =
      Nat.card (Subgroup.zpowers a) := by
    intro a c
    exact Subgroup.card_map_of_injective (MulAut.conj c).injective
  apply Subgroup.eq_of_le_of_card_ge (hle x y s h1)
  rw [hcard]
  have := Subgroup.card_le_of_le (hle y x t h2)
  rw [hcard] at this
  exact this

end G
end PadicSections

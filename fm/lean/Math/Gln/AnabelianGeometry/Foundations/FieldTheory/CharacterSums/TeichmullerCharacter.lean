import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.RootOfUnityLift

namespace PadicSections
namespace G

variable (PP : ValuationSubring (AlgebraicClosure ℚ)) {F : Type} [Field F] [Fintype F]
  (τ : F →+* IsLocalRing.ResidueField PP)

include τ in
theorem card_sub_one_ne_zero_residueField : (((Fintype.card F - 1 : ℕ) : IsLocalRing.ResidueField PP)) ≠ 0 := by
  have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hc : ((Fintype.card F : ℕ) : IsLocalRing.ResidueField PP) = 0 := by
    rw [← map_natCast τ, FiniteField.cast_card_eq_zero, map_zero]
  rw [Nat.cast_sub h1, hc]; simp

theorem exists_rootOfUnity_residue_eq_inv (x : F) (hx : x ≠ 0) :
    ∃ a : PP, a ^ (Fintype.card F - 1) = 1 ∧ IsLocalRing.residue PP a = (τ x)⁻¹ :=
  exists_rootOfUnity_residue_eq PP (card_sub_one_ne_zero_residueField PP τ) _ (by
    rw [inv_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one x hx, map_one, inv_one])

open Classical in
noncomputable def InvTeichmullerCharacter (x : F) : PP :=
  if hx : x = 0 then 0 else Classical.choose (exists_rootOfUnity_residue_eq_inv PP τ x hx)

theorem invTeichmullerCharacter_zero : InvTeichmullerCharacter PP τ 0 = 0 := by simp [InvTeichmullerCharacter]

theorem invTeichmullerCharacter_spec (x : F) (hx : x ≠ 0) :
    InvTeichmullerCharacter PP τ x ^ (Fintype.card F - 1) = 1 ∧
      IsLocalRing.residue PP (InvTeichmullerCharacter PP τ x) = (τ x)⁻¹ := by
  simp only [InvTeichmullerCharacter, dif_neg hx]
  exact Classical.choose_spec (exists_rootOfUnity_residue_eq_inv PP τ x hx)

theorem invTeichmullerCharacter_eq_of_residue_eq (x : F) (hx : x ≠ 0) (a : PP) (ha : a ^ (Fintype.card F - 1) = 1)
    (hr : IsLocalRing.residue PP a = (τ x)⁻¹) : InvTeichmullerCharacter PP τ x = a :=
  rootOfUnity_eq_of_residue_eq PP (card_sub_one_ne_zero_residueField PP τ) _ _ (invTeichmullerCharacter_spec PP τ x hx).1 ha
    (by rw [(invTeichmullerCharacter_spec PP τ x hx).2, hr])

theorem invTeichmullerCharacter_one : InvTeichmullerCharacter PP τ 1 = 1 :=
  invTeichmullerCharacter_eq_of_residue_eq PP τ 1 one_ne_zero 1 (one_pow _) (by simp)

theorem invTeichmullerCharacter_mul (x y : F) :
    InvTeichmullerCharacter PP τ (x * y) = InvTeichmullerCharacter PP τ x * InvTeichmullerCharacter PP τ y := by
  by_cases hx : x = 0
  · simp [hx, invTeichmullerCharacter_zero]
  by_cases hy : y = 0
  · simp [hy, invTeichmullerCharacter_zero]
  apply invTeichmullerCharacter_eq_of_residue_eq PP τ _ (mul_ne_zero hx hy)
  · rw [mul_pow, (invTeichmullerCharacter_spec PP τ x hx).1, (invTeichmullerCharacter_spec PP τ y hy).1, one_mul]
  · rw [map_mul, (invTeichmullerCharacter_spec PP τ x hx).2, (invTeichmullerCharacter_spec PP τ y hy).2, map_mul,
      mul_inv]

theorem eq_one_of_invTeichmullerCharacter_eq_one (x : F) (hx : x ≠ 0) (h : InvTeichmullerCharacter PP τ x = 1) : x = 1 := by
  have := (invTeichmullerCharacter_spec PP τ x hx).2
  rw [h, map_one] at this
  have h2 : τ x = 1 := by rw [← inv_inv (τ x), ← this, inv_one]
  exact τ.injective (by rw [h2, map_one])

theorem residue_invTeichmullerCharacter (x : F) :
    IsLocalRing.residue PP (InvTeichmullerCharacter PP τ x) = (τ x)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx, invTeichmullerCharacter_zero]
  · exact (invTeichmullerCharacter_spec PP τ x hx).2

end G
end PadicSections

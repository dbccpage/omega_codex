import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.Statements

noncomputable section

namespace PadicSections
namespace G
namespace CubeFibreCharacterSum

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

lemma prim (hq : Fintype.card F = 64) : ∃ ζ : F, IsPrimitiveRoot ζ 3 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, hq] at hg
  refine ⟨((g ^ 21 : Fˣ) : F), IsPrimitiveRoot.coe_units_iff.mpr ?_⟩
  have : orderOf (g ^ 21) = 3 := by
    rw [orderOf_pow' g (by norm_num), hg]; norm_num
  rw [← this]
  exact IsPrimitiveRoot.orderOf _

lemma cube_card (hq : Fintype.card F = 64) :
    (Finset.univ.filter fun ζ : F => ζ ^ 3 = 1).card = 3 := by
  obtain ⟨ζ, hζ⟩ := prim hq
  calc (Finset.univ.filter fun ζ : F => ζ ^ 3 = 1).card = (Polynomial.nthRootsFinset 3 (1 : F)).card := by
        congr 1
        ext a
        simp [Polynomial.mem_nthRootsFinset (by norm_num : 0 < 3)]
    _ = 3 := hζ.card_nthRootsFinset

lemma units_sum (g : F → AlgebraicClosure ℚ) (hg : g 0 = 0) :
    ∑ y : Fˣ, g (y : F) = ∑ a : F, g a := by
  rw [← Finset.sum_erase Finset.univ hg]
  refine Finset.sum_bij' (fun y _ => (y : F)) (fun a ha => Units.mk0 a (Finset.ne_of_mem_erase ha))
    (fun y _ => Finset.mem_erase.mpr ⟨y.ne_zero, Finset.mem_univ _⟩) (fun _ _ => Finset.mem_univ _)
    (fun y _ => by simp) (fun a _ => by simp) (fun _ _ => rfl)

theorem sum_char_inv_cube_eq (hq : Fintype.card F = 64) {χ : F → AlgebraicClosure ℚ} (hχ : IsOrderTwentyOneChar χ) (n : F)
    (hn : n ≠ 0) :
    ∑ x : Fˣ, (if n ^ 3 = ((x⁻¹ : Fˣ) : F) ^ 3 then χ ((x⁻¹ : Fˣ) : F) else 0) = 3 * χ n := by
  obtain ⟨c0, c1, cmul, ck⟩ := hχ
  rw [show (∑ x : Fˣ, (if n ^ 3 = ((x⁻¹ : Fˣ) : F) ^ 3 then χ ((x⁻¹ : Fˣ) : F) else 0)) =
      ∑ y : Fˣ, (if n ^ 3 = (y : F) ^ 3 then χ (y : F) else 0) from
    Fintype.sum_equiv (Equiv.inv Fˣ) _ _ (fun x => rfl)]
  rw [units_sum (fun a => if n ^ 3 = a ^ 3 then χ a else 0) (by simp [c0])]
  rw [show (∑ a : F, (if n ^ 3 = a ^ 3 then χ a else 0)) =
      ∑ ζ : F, (if ζ ^ 3 = 1 then χ n else 0) from
    Fintype.sum_equiv (Equiv.mulLeft₀ n⁻¹ (inv_ne_zero hn)) _ _ (fun a => by
      show (if n ^ 3 = a ^ 3 then χ a else 0) = (if (n⁻¹ * a) ^ 3 = 1 then χ n else 0)
      by_cases ha : n ^ 3 = a ^ 3
      · have ha0 : a ≠ 0 := by
          intro h; rw [h] at ha; exact hn (by simpa using ha)
        rw [if_pos ha, if_pos (by rw [mul_pow, ← ha, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hn)])]
        have h1 : χ (n⁻¹ * a) = 1 := (ck _ (mul_ne_zero (inv_ne_zero hn) ha0)).mpr
          (by rw [mul_pow, ← ha, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hn)])
        have : a = n * (n⁻¹ * a) := by field_simp
        rw [this, cmul, h1, mul_one]
      · rw [if_neg ha, if_neg]
        intro h
        apply ha
        rw [mul_pow, inv_pow] at h
        field_simp at h
        exact h.symm)]
  rw [← Finset.sum_filter, Finset.sum_const, cube_card hq]
  simp

end CubeFibreCharacterSum
end G
end PadicSections

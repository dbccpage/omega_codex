import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.FixedPointSystem

noncomputable section

namespace PadicSections
namespace G

theorem neg_one_pow_eq_neg_one_pow_zmod_val (b : ZMod 2) (n : ℕ) (hn : n % 2 = b.val) :
    ((-1 : AlgebraicClosure ℚ)) ^ n = (-1) ^ b.val := by
  rw [← hn, ← Nat.mod_add_div n 2, pow_add, pow_mul]; simp

theorem kloostermanWeight_mul {F : Type} [Field F] (χ : F → AlgebraicClosure ℚ) (hχ : IsOrderTwentyOneChar χ)
    (h k : ShiftScaleGroup 2 F) : KloostermanWeight χ (h * k) = KloostermanWeight χ h * KloostermanWeight χ k := by
  obtain ⟨_, _, hχm, _⟩ := hχ
  unfold KloostermanWeight
  have e1 : (-1 : AlgebraicClosure ℚ) ^ (Multiplicative.toAdd (h * k).1).val =
      (-1) ^ (Multiplicative.toAdd h.1).val * (-1) ^ (Multiplicative.toAdd k.1).val := by
    rw [← pow_add]
    refine (neg_one_pow_eq_neg_one_pow_zmod_val _ _ ?_).symm
    rw [Prod.fst_mul, toAdd_mul, ZMod.val_add]
  rw [e1, Prod.snd_mul, mul_inv, Units.val_mul, hχm]
  ring

theorem kloostermanWeight_one {F : Type} [Field F] (χ : F → AlgebraicClosure ℚ) (hχ : IsOrderTwentyOneChar χ) :
    KloostermanWeight χ (1 : ShiftScaleGroup 2 F) = 1 := by
  obtain ⟨_, h1, _, _⟩ := hχ
  simp [KloostermanWeight, h1]


theorem exists_unit_pow_six_ne_one {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : Fintype.card F = 64) :
    ∃ y : Fˣ, y ^ 6 ≠ 1 := by
  by_contra hne
  simp only [not_exists, not_not] at hne
  have h1 := IsCyclic.card_pow_eq_one_le (α := Fˣ) (n := 6) (by norm_num)
  have h2 : (Finset.univ.filter fun a : Fˣ => a ^ 6 = 1) = Finset.univ := by
    ext a; simp [hne a]
  rw [h2, Finset.card_univ, Fintype.card_units, hF] at h1
  norm_num at h1

theorem sum_orderTwentyOneChar_sq_eq_zero {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : Fintype.card F = 64)
    (χ : F → AlgebraicClosure ℚ) (hχ : IsOrderTwentyOneChar χ) :
    ∑ x : Fˣ, χ (x : F) ^ 2 = 0 := by
  obtain ⟨_, _, hχm, hχ3⟩ := hχ
  obtain ⟨y, hy⟩ := exists_unit_pow_six_ne_one hF
  have hc : χ (y : F) ^ 2 ≠ 1 := by
    intro h
    rw [sq, ← hχm, hχ3 _ (by simp)] at h
    apply hy
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one]
    calc (y : F) ^ 6 = ((y : F) * y) ^ 3 := by ring
      _ = 1 := h
  set S := ∑ x : Fˣ, χ (x : F) ^ 2 with hS
  have e : S = χ (y : F) ^ 2 * S := by
    rw [hS, Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft y) _ _ fun x => ?_).symm
    simp [Units.val_mul, hχm, mul_pow]
  have : (1 - χ (y : F) ^ 2) * S = 0 := by rw [sub_mul, one_mul, ← e, sub_self]
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h).symm hc
  · exact h

theorem sum_kloostermanWeight_mul_swap_inv {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : Fintype.card F = 64)
    (χ : F → AlgebraicClosure ℚ) (hχ : IsOrderTwentyOneChar χ) :
    ∑ k : ShiftScaleGroup 2 F, KloostermanWeight χ k * KloostermanWeight χ ((k.1, k.2⁻¹)⁻¹ : ShiftScaleGroup 2 F) = 0 := by
  have e : ∀ k : ShiftScaleGroup 2 F, KloostermanWeight χ k * KloostermanWeight χ ((k.1, k.2⁻¹)⁻¹ : ShiftScaleGroup 2 F) =
      χ ((k.2⁻¹ : Fˣ) : F) ^ 2 := by
    intro k
    rw [← kloostermanWeight_mul χ hχ]
    have : k * ((k.1, k.2⁻¹)⁻¹ : ShiftScaleGroup 2 F) = (1, k.2 * k.2) := by
      ext <;> simp
    rw [this]
    obtain ⟨_, h1, hχm, _⟩ := hχ
    simp [KloostermanWeight, hχm, sq]
  simp_rw [e]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ]
  have : ∑ y : Fˣ, χ ((y⁻¹ : Fˣ) : F) ^ 2 = 0 := by
    rw [← sum_orderTwentyOneChar_sq_eq_zero hF χ hχ]
    exact Fintype.sum_equiv (Equiv.inv _) _ _ fun x => rfl
  rw [this, smul_zero]

theorem sum_kloostermanWeight_swap_mul_inv {F : Type} [Field F] [Fintype F] [DecidableEq F] (hF : Fintype.card F = 64)
    (χ : F → AlgebraicClosure ℚ) (hχ : IsOrderTwentyOneChar χ) :
    ∑ k : ShiftScaleGroup 2 F, KloostermanWeight χ ((k.1, k.2⁻¹) : ShiftScaleGroup 2 F) * KloostermanWeight χ k⁻¹ = 0 := by
  rw [← sum_kloostermanWeight_mul_swap_inv hF χ hχ]
  exact Fintype.sum_equiv (Equiv.prodCongr (Equiv.refl _) (Equiv.inv _)) _ _ fun k => by
    simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.inv_apply, Prod.map, id, inv_inv]

end G
end PadicSections

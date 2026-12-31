import Mathlib

namespace PadicSections
namespace G

theorem primitiveRoot_pow_eq_pow_iff_zmod {E : Type} [Field E] {ζ : E} {n : ℕ} [NeZero n] (h : IsPrimitiveRoot ζ n)
    (a b : ℕ) : ζ ^ a = ζ ^ b ↔ (a : ZMod n) = b := by
  have hf : IsOfFinOrder ζ :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero (NeZero.ne n), h.pow_eq_one⟩
  rw [ZMod.natCast_eq_natCast_iff, h.eq_orderOf]
  exact hf.pow_eq_pow_iff_modEq

theorem primitiveRoot_pow_val_add {E : Type} [Field E] {ζ : E} {n : ℕ} [NeZero n] (h : IsPrimitiveRoot ζ n)
    (x y : ZMod n) : ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val := by
  rw [← pow_add, primitiveRoot_pow_eq_pow_iff_zmod h]
  simp

theorem primitiveRoot_pow_val_natCast {E : Type} [Field E] {ζ : E} {n : ℕ} [NeZero n] (h : IsPrimitiveRoot ζ n)
    (a : ℕ) : ζ ^ ((a : ZMod n)).val = ζ ^ a := by
  rw [primitiveRoot_pow_eq_pow_iff_zmod h]
  simp

theorem exists_eq_primitiveRoot_pow_mul_of_pow_eq {E : Type} [Field E] {ζ : E} {n : ℕ} [NeZero n] (h : IsPrimitiveRoot ζ n)
    {y Y : E} (hy : y ≠ 0) (hY : Y ^ n = y ^ n) : ∃ i : ℕ, Y = ζ ^ i * y := by
  have h1 : (Y / y) ^ n = 1 := by
    rw [div_pow, hY, div_self (pow_ne_zero _ hy)]
  obtain ⟨i, -, hi⟩ := h.eq_pow_of_pow_eq_one h1
  exact ⟨i, by rw [hi, div_mul_cancel₀ _ hy]⟩

end G
end PadicSections

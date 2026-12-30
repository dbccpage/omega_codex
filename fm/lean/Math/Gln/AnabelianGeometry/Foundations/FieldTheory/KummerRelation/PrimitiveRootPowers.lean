import Mathlib

namespace PadicSections
namespace G

theorem primitiveRoot_pow_eq_pow_iff_modEq {F : Type} [Field F] {z : F} {n : ℕ} (hz : IsPrimitiveRoot z n)
    (hn : 0 < n) {i j : ℕ} : z ^ i = z ^ j ↔ i ≡ j [MOD n] := by
  rw [hz.eq_orderOf]
  exact (hz.isOfFinOrder hn.ne').pow_eq_pow_iff_modEq

theorem pow_eq_pow_of_primitiveRoot_pow_eq {F F' : Type} [Field F] [Field F'] {z : F} {z' : F'} {n : ℕ}
    (hz : IsPrimitiveRoot z n) (hz' : IsPrimitiveRoot z' n) (hn : 0 < n) {i j : ℕ}
    (h : z ^ i = z ^ j) : z' ^ i = z' ^ j :=
  (primitiveRoot_pow_eq_pow_iff_modEq hz' hn).2 ((primitiveRoot_pow_eq_pow_iff_modEq hz hn).1 h)

theorem exists_eq_primitiveRoot_pow_mul {F : Type} [Field F] {z : F} {n : ℕ} (hz : IsPrimitiveRoot z n)
    (hn : 0 < n) {y w : F} (hy : y ≠ 0) (h : w ^ n = y ^ n) : ∃ i : ℕ, w = z ^ i * y := by
  have h1 : (w / y) ^ n = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hy)]
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one h1
  exact ⟨i, by rw [hi, div_mul_cancel₀ _ hy]⟩

theorem exists_eq_primitiveRoot_pow {F : Type} [Field F] {z : F} {n : ℕ} (hz : IsPrimitiveRoot z n)
    (hn : 0 < n) {w : F} (h : w ^ n = 1) : ∃ i : ℕ, w = z ^ i := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one h
  exact ⟨i, hi.symm⟩

theorem exists_primitiveRoot_pow_eq_pow_mul_pow {F : Type} [Field F] {z : F} {n : ℕ} (hz : IsPrimitiveRoot z n)
    (hn : 0 < n) (i j : ℕ) : ∃ k : ℕ, z ^ i = z ^ k * z ^ j := by
  have hz0 : z ≠ 0 := hz.ne_zero hn.ne'
  refine exists_eq_primitiveRoot_pow_mul hz hn (pow_ne_zero _ hz0) ?_
  rw [← pow_mul, ← pow_mul, mul_comm i, mul_comm j, pow_mul, pow_mul, hz.pow_eq_one, one_pow, one_pow]

end G
end PadicSections

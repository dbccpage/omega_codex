import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusPowerCongruence

open Polynomial

variable {R : Type} [CommRing R]

theorem contract_contract {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (f : R[X]) :
    contract a (contract b f) = contract (b * a) f := by
  ext n
  rw [coeff_contract ha, coeff_contract hb, coeff_contract (Nat.mul_ne_zero hb ha)]
  congr 1; ring

theorem contract_expand_mul {q : ℕ} (hq : q ≠ 0) (g f : R[X]) :
    contract q (expand R q g * f) = g * contract q f := by
  induction g using Polynomial.induction_on' with
  | add g1 g2 h1 h2 =>
    rw [map_add, add_mul, add_mul, ← h1, ← h2]
    ext n; simp [coeff_contract hq]
  | monomial k a =>
    ext n
    rw [coeff_contract hq, expand_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul',
      coeff_contract hq]
    have hq0 : 0 < q := Nat.pos_of_ne_zero hq
    by_cases hk : k ≤ n
    · have h1 : k * q ≤ n * q := Nat.mul_le_mul_right q hk
      rw [if_pos h1, if_pos hk]
      congr 2
      rw [Nat.sub_mul]
    · have h1 : ¬ k * q ≤ n * q := by
        intro h; exact hk (Nat.le_of_mul_le_mul_right h hq0)
      rw [if_neg h1, if_neg hk]

theorem sub_pow_congr (p f : ℕ) (hp : p.Prime) (x y : R) :
    (p : R) ∣ (x - y) ^ (p ^ f) - (x ^ (p ^ f) - y ^ (p ^ f)) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp x (-y) f
  obtain ⟨s, hs⟩ := exists_add_pow_prime_pow_eq hp (1 : R) (-1) f
  have h0 : ((1 : R) + -1) ^ (p ^ f) = 0 := by
    rw [add_neg_cancel, zero_pow (pow_ne_zero _ hp.ne_zero)]
  rw [h0] at hs
  have hn : (-y) ^ (p ^ f) = (-1) ^ (p ^ f) * y ^ (p ^ f) := by rw [neg_pow]
  have hm : ((-1 : R)) ^ (p ^ f) = -1 - p * 1 * (-1) * s := by
    linear_combination (-1 : R) * hs
  rw [sub_eq_add_neg x y, hr, hn, hm]
  exact ⟨x * (-y) * r + s * y ^ (p ^ f), by ring⟩

theorem pow_congr {p f κ : ℕ} (hf : 1 ≤ f) (hz : (p : R) ^ κ = 0) {a b : R}
    (h : (p : R) ∣ a - b) : a ^ ((p ^ f) ^ (κ - 1)) = b ^ ((p ^ f) ^ (κ - 1)) := by
  rcases Nat.eq_zero_or_pos κ with h0 | hκ
  · subst h0
    have : Subsingleton R := subsingleton_of_zero_eq_one (by rw [← hz, pow_zero])
    exact Subsingleton.elim _ _
  · rw [← pow_mul]
    have hd := dvd_sub_pow_of_dvd_sub h (f * (κ - 1))
    have hle : κ ≤ f * (κ - 1) + 1 := by
      have : κ - 1 ≤ f * (κ - 1) := Nat.le_mul_of_pos_left _ hf
      omega
    obtain ⟨r, hr⟩ := (pow_dvd_pow (p : R) hle).trans hd
    rw [← sub_eq_zero, hr, hz, zero_mul]

end FrobeniusPowerCongruence
end Hzk
end G
end PadicSections

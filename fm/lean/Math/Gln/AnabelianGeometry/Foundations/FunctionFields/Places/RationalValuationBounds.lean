import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.PointStatements

open Polynomial

namespace PadicSections
namespace H

section
variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

theorem value_le_of_mul_le_mul_right {a b c : Γ₀} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b := by
  have := mul_le_mul_left h c⁻¹
  rwa [mul_assoc, mul_assoc, mul_inv_cancel₀ hc, mul_one, mul_one] at this

theorem value_mul_lt_of_lt_one {a b : Γ₀} (ha : a ≠ 0) (hb : b < 1) : a * b < a := by
  by_contra h
  push Not at h
  have : 1 * a ≤ b * a := by rwa [one_mul, mul_comm]
  exact absurd (value_le_of_mul_le_mul_right ha this) (not_le.2 hb)

theorem algebraicValuation_pow_lt {a : Γ₀} (ha : a < 1) : ∀ n : ℕ, 0 < n → a ^ n < 1
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by simpa using ha
  | n + 2, _ => by
    rw [pow_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ha.le) (algebraicValuation_pow_lt ha (n + 1) (Nat.succ_pos n))
end

variable {E : Type} [Field E] (O : ValuationSubring E)

theorem valuation_intCast_le_one₃ (n : ℤ) : O.valuation (n : E) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (intCast_mem O n)

theorem valuation_intCast_eq_one_of_not_dvd (p : ℕ) (hp : p.Prime) (hv : O.valuation (p : E) < 1) (n : ℤ)
    (h : ¬ (p : ℤ) ∣ n) : O.valuation (n : E) = 1 := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨a, b, hab⟩ := (Irreducible.coprime_iff_not_dvd hpz.irreducible).2 h
  refine le_antisymm (valuation_intCast_le_one₃ O n) ?_
  by_contra hlt
  push Not at hlt
  have h1 : O.valuation (((a * p + b * n : ℤ)) : E) < 1 := by
    push_cast
    apply Valuation.map_add_lt
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_intCast_le_one₃ O a)) (by exact_mod_cast hv)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_intCast_le_one₃ O b)) hlt
  rw [hab] at h1
  simp at h1

theorem exists_prime_pow_le_valuation_natCast (p : ℕ) (hp : p.Prime) (hv : O.valuation (p : E) < 1) (m : ℕ) (hm : m ≠ 0) :
    ∃ k : ℕ, O.valuation (p : E) ^ k ≤ O.valuation (m : E) := by
  obtain ⟨e, m', hnd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  refine ⟨e, ?_⟩
  have h1 := valuation_intCast_eq_one_of_not_dvd O p hp hv (m' : ℤ) (by exact_mod_cast hnd)
  simp only [Int.cast_natCast] at h1
  push_cast
  rw [map_mul, map_pow, h1, mul_one]

theorem int_ge (p : ℕ) (hp : p.Prime) (hv : O.valuation (p : E) < 1) (n : ℤ) (hn : n ≠ 0) :
    ∃ k : ℕ, O.valuation (p : E) ^ k ≤ O.valuation (n : E) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using exists_prime_pow_le_valuation_natCast O p hp hv m (by exact_mod_cast hn)
  · simpa [Valuation.map_neg] using exists_prime_pow_le_valuation_natCast O p hp hv m (by simpa using hn)

end H
end PadicSections

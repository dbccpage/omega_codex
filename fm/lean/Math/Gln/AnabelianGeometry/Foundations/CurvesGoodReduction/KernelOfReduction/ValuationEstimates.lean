import Mathlib

namespace PadicSections
namespace V

section Est

variable {F : Type} [Field F] (A : ValuationSubring F)

theorem valuation_intCast_le_one₄ (n : ℤ) : A.valuation (n : F) ≤ 1 :=
  (A.valuation_le_one_iff _).2 (intCast_mem A n)

theorem valuation_natCast_le_one₄ (n : ℕ) : A.valuation (n : F) ≤ 1 :=
  (A.valuation_le_one_iff _).2 (natCast_mem A n)

theorem valuation_le_one_of_le_of_lt_one {y ρ : F} (hy : A.valuation y ≤ A.valuation ρ) (hρ : A.valuation ρ < 1) :
    A.valuation y ≤ 1 := hy.trans hρ.le

theorem valuation_one_sub_eq_one {y ρ : F} (hy : A.valuation y ≤ A.valuation ρ)
    (hρ : A.valuation ρ < 1) : A.valuation (1 - y) = 1 :=
  Valuation.map_one_sub_of_lt _ (lt_of_le_of_lt hy hρ)

theorem valuation_one_sub_pow_sub_le_sq {y ρ : F} (hy : A.valuation y ≤ A.valuation ρ) (hρ : A.valuation ρ < 1)
    (m : ℕ) : A.valuation ((1 - y) ^ m - (1 - (m : F) * y)) ≤ A.valuation ρ ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : (1 - y) ^ (m + 1) - (1 - ((m + 1 : ℕ) : F) * y) =
        (1 - y) * ((1 - y) ^ m - (1 - (m : F) * y)) + (m : F) * y ^ 2 := by
      push_cast; ring
    rw [e]
    apply Valuation.map_add_le
    · rw [map_mul, valuation_one_sub_eq_one A hy hρ, one_mul]
      exact ih
    · rw [map_mul, map_pow]
      calc A.valuation (m : F) * A.valuation y ^ 2 ≤ 1 * A.valuation ρ ^ 2 :=
            mul_le_mul' (valuation_natCast_le_one₄ A m) (pow_le_pow_left₀ zero_le hy 2)
        _ = A.valuation ρ ^ 2 := one_mul _

theorem valuation_one_sub_zpow_sub_le_sq {y ρ : F} (hy : A.valuation y ≤ A.valuation ρ) (hρ : A.valuation ρ < 1)
    (n : ℤ) : A.valuation ((1 - y) ^ n - (1 - (n : F) * y)) ≤ A.valuation ρ ^ 2 := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast, Int.cast_natCast]
    exact valuation_one_sub_pow_sub_le_sq A hy hρ m
  · have h1 : A.valuation (1 - y) = 1 := valuation_one_sub_eq_one A hy hρ
    have h0 : (1 - y) ≠ 0 := by
      intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
    set y' : F := -(y * (1 - y)⁻¹) with hy'
    have hv' : A.valuation y' = A.valuation y := by
      rw [hy', Valuation.map_neg, map_mul, map_inv₀, h1, inv_one, mul_one]
    have hy'' : A.valuation y' ≤ A.valuation ρ := hv' ▸ hy
    have hinv : (1 - y)⁻¹ = 1 - y' := by
      rw [hy']; field_simp; ring
    have e : (1 - y) ^ (-(m : ℤ)) - (1 - ((-(m : ℤ) : ℤ) : F) * y) =
        ((1 - y') ^ m - (1 - (m : F) * y')) + (m : F) * y ^ 2 * (1 - y)⁻¹ := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, hinv]
      rw [hy']; push_cast; field_simp; ring
    rw [e]
    apply Valuation.map_add_le
    · exact valuation_one_sub_pow_sub_le_sq A hy'' hρ m
    · rw [map_mul, map_mul, map_inv₀, h1, inv_one, mul_one, map_pow]
      calc A.valuation (m : F) * A.valuation y ^ 2 ≤ 1 * A.valuation ρ ^ 2 :=
            mul_le_mul' (valuation_natCast_le_one₄ A m) (pow_le_pow_left₀ zero_le hy 2)
        _ = A.valuation ρ ^ 2 := one_mul _

theorem valuation_one_sub_zpow_eq_one {y ρ : F} (hy : A.valuation y ≤ A.valuation ρ)
    (hρ : A.valuation ρ < 1) (n : ℤ) : A.valuation ((1 - y) ^ n) = 1 := by
  rw [map_zpow₀, valuation_one_sub_eq_one A hy hρ, one_zpow]

theorem valuation_prod_one_sub_zpow_sub_le_sq {ι : Type} (s : Finset ι) (y : ι → F) (n : ι → ℤ) {ρ : F}
    (hρ : A.valuation ρ < 1) (hy : ∀ a ∈ s, A.valuation (y a) ≤ A.valuation ρ) :
    A.valuation (∏ a ∈ s, (1 - y a) ^ (n a) - (1 - ∑ a ∈ s, (n a : F) * y a)) ≤
      A.valuation ρ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    have hyb := hy b (Finset.mem_insert_self b s)
    have hys : ∀ a ∈ s, A.valuation (y a) ≤ A.valuation ρ :=
      fun a ha => hy a (Finset.mem_insert_of_mem ha)
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    set X := (1 - y b) ^ (n b)
    set P := ∏ a ∈ s, (1 - y a) ^ (n a)
    set S := ∑ a ∈ s, (n a : F) * y a
    have e : X * P - (1 - ((n b : F) * y b + S)) = ((n b : F) * y b) * S +
        (1 - (n b : F) * y b) * (P - (1 - S)) + (X - (1 - (n b : F) * y b)) * P := by ring
    have hnb : A.valuation ((n b : F) * y b) ≤ A.valuation ρ := by
      rw [map_mul]
      calc A.valuation (n b : F) * A.valuation (y b) ≤ 1 * A.valuation ρ :=
            mul_le_mul' (valuation_intCast_le_one₄ A _) hyb
        _ = A.valuation ρ := one_mul _
    have hS : A.valuation S ≤ A.valuation ρ := by
      apply Valuation.map_sum_le
      intro a ha
      rw [map_mul]
      calc A.valuation (n a : F) * A.valuation (y a) ≤ 1 * A.valuation ρ :=
            mul_le_mul' (valuation_intCast_le_one₄ A _) (hys a ha)
        _ = A.valuation ρ := one_mul _
    have hP : A.valuation P = 1 := by
      simp only [P, map_prod]
      exact Finset.prod_eq_one fun a ha => valuation_one_sub_zpow_eq_one A (hys a ha) hρ (n a)
    rw [e]
    apply Valuation.map_add_le
    · apply Valuation.map_add_le
      · rw [map_mul, sq]; exact mul_le_mul' hnb hS
      · rw [map_mul]
        calc A.valuation (1 - (n b : F) * y b) * A.valuation (P - (1 - S)) ≤
              1 * A.valuation ρ ^ 2 := by
              refine mul_le_mul' ?_ (ih hys)
              exact Valuation.map_sub_le _ (by rw [map_one]) (valuation_le_one_of_le_of_lt_one A hnb hρ)
          _ = A.valuation ρ ^ 2 := one_mul _
    · rw [map_mul, hP, mul_one]
      exact valuation_one_sub_zpow_sub_le_sq A hyb hρ (n b)

end Est

end V
end PadicSections

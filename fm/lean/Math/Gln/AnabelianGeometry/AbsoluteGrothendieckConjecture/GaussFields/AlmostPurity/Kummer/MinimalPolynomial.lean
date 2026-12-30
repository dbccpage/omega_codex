import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Kummer.Interpolation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Kummer.ValueGroup

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial

variable {N : Type*} [Field N] (v : AddValuation N (WithTop ℝ))

theorem le_addValuation_one_add_pow_sub_terms (p : ℕ) [hp : Fact p.Prime] (hvp : (1 : WithTop ℝ) ≤ v (p : N)) {t : N}
    {β : ℝ} (hβ : 0 ≤ β) (ht : (β : WithTop ℝ) ≤ v t) :
    ((1 + 2 * β : ℝ) : WithTop ℝ) ≤ v ((1 + t) ^ p - 1 - (p : N) * t - t ^ p) := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, (Nat.sub_add_cancel hp.out.two_le).symm⟩
  have h := add_pow t 1 p
  rw [hq, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ'] at h
  have key : (1 + t) ^ p - 1 - (p : N) * t - t ^ p = ∑ i ∈ Finset.range q,
      t ^ (i + 2) * (((q + 2).choose (i + 2) : ℕ) : N) := by
    rw [add_comm (1 : N) t, hq, h]; push_cast; simp; ring
  rw [key]
  apply le_addValuation_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hc : (1 : WithTop ℝ) ≤ v (((q + 2).choose (i + 2) : ℕ) : N) := by
    rw [← hq]; exact choose_val v p hvp (by omega) (by omega)
  have ht0 : 0 ≤ v t := le_trans (by exact_mod_cast hβ) ht
  have h2 : ((β + β : ℝ) : WithTop ℝ) ≤ v (t ^ (i + 2)) := by
    rw [pow_succ]
    exact coe_add_le_addValuation_mul v (le_addValuation_pow_of_nonneg v hβ ht (by omega)) ht
  have h3 := add_le_addValuation_mul_withTop v h2 hc
  have e : ((1 + 2 * β : ℝ) : WithTop ℝ) = (β : WithTop ℝ) + (β : WithTop ℝ) + 1 := by
    rw [← WithTop.coe_add, ← WithTop.coe_one, ← WithTop.coe_add]; congr 1; ring
  rw [e]; exact h3

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂

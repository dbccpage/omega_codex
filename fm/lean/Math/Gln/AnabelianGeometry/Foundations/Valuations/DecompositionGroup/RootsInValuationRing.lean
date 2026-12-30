import Mathlib

namespace PadicSections
namespace G
namespace FamCut

theorem eq_of_pow_eq_self_of_residue_eq {L : Type} [Field L] (A : ValuationSubring L) (q : ℕ)
    (hq : ((q : ℕ) : IsLocalRing.ResidueField A) = 0) (x y : A) (hx : x ^ q = x) (hy : y ^ q = y)
    (hr : IsLocalRing.residue A x = IsLocalRing.residue A y) : x = y := by
  by_contra hne
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hS : (∑ i ∈ Finset.range q, x ^ i * y ^ (q - 1 - i)) * (x - y) = 1 * (x - y) := by
    rw [geom_sum₂_mul, hx, hy, one_mul]
  have hS1 := mul_right_cancel₀ hsub hS
  have h2 := congrArg (IsLocalRing.residue A) hS1
  rw [map_sum, map_one] at h2
  simp only [map_mul, map_pow, ← hr] at h2
  have hc : ∀ i ∈ Finset.range q, (IsLocalRing.residue A x) ^ i * (IsLocalRing.residue A x) ^ (q - 1 - i)
      = (IsLocalRing.residue A x) ^ (q - 1) := by
    intro i hi
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.mp hi
    omega
  rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hq, zero_mul] at h2
  exact zero_ne_one h2

theorem mem_valuationSubring_of_pow_eq_self₂ {L : Type} [Field L] (A : ValuationSubring L) (q : ℕ) (hq : 2 ≤ q) (x : L)
    (hx : x ^ q = x) : x ∈ A := by
  rcases A.mem_or_inv_mem x with h | h
  · exact h
  · by_cases h0 : x = 0
    · rw [h0]; exact A.zero_mem
    · have h1 : x ^ (q - 1) = 1 := by
        have e : x ^ q = x ^ (q - 1) * x := by rw [← pow_succ]; congr 1; omega
        rw [e] at hx
        exact mul_right_cancel₀ h0 (hx.trans (one_mul x).symm)
      have h3 : x * x ^ (q - 2) = 1 := by
        rw [← pow_succ']
        have : q - 2 + 1 = q - 1 := by omega
        rw [this, h1]
      have h4 : x = (x ^ (q - 2))⁻¹ := eq_inv_of_mul_eq_one_left h3
      rw [h4, ← inv_pow]
      exact A.pow_mem h _

theorem valuationSubring_isUnit_iff_not_zero_or_inv_notMem {L : Type} [Field L] (A : ValuationSubring L) (a : A) :
    IsUnit a ↔ ¬ ((a : L) = 0 ∨ (a : L)⁻¹ ∉ A) := by
  rw [← ValuationSubring.mem_nonunits_iff_or, ValuationSubring.coe_mem_nonunits_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

end FamCut
end G
end PadicSections

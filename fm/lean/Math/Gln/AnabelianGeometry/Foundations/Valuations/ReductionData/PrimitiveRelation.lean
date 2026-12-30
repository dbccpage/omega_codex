import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.PolynomialValues

noncomputable section

namespace PadicSections
namespace G

open Finset in
theorem GrdDataExIncB_core {L : Type} [Field L] (W W' : ValuationSubring L) (hle : W ≤ W')
    (y : L) (hy : W.valuation y < 1) (hy' : W'.valuation y = 1) (N : ℕ) (a : ℕ → L)
    (hsum : ∑ i ∈ range (N + 1), a i * y ^ i = 0) (hmem : ∀ i, W.valuation (a i) ≤ 1)
    (hdi : ∀ i, W.valuation (a i) = 1 ∨ W'.valuation (a i) < 1)
    (hex : ∃ i, i ≤ N ∧ W.valuation (a i) = 1) : False := by
  classical
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy'
  have hvy : 0 < W.valuation y := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hy0
  set j := Nat.find hex with hj
  have hjspec : j ≤ N ∧ W.valuation (a j) = 1 := Nat.find_spec hex
  have hlt : ∀ i < j, W'.valuation (a i) < 1 := by
    intro i hi
    rcases hdi i with h | h
    · exact absurd ⟨le_trans hi.le hjspec.1, h⟩ (Nat.find_min hex hi)
    · exact h
  have hbound : ∀ i ∈ (range (N + 1)).erase j, W.valuation (a i * y ^ i) < W.valuation y ^ j := by
    intro i hi
    have hij : i ≠ j := (mem_erase.1 hi).1
    rw [map_mul, map_pow]
    rcases lt_or_gt_of_ne hij with h | h
    ·
      have h1 : W'.valuation (a i * (y ^ (j - i))⁻¹) < 1 := by
        rw [map_mul, map_inv₀, map_pow, hy', one_pow, inv_one, mul_one]; exact hlt i h
      have h2 := GrdDataExIncA_mono_lt W W' hle _ h1
      rw [map_mul, map_inv₀, map_pow] at h2
      have hp : 0 < W.valuation y ^ (j - i) := pow_pos hvy _
      have h3 : W.valuation (a i) < W.valuation y ^ (j - i) := by
        have := mul_lt_mul_of_pos_right h2 hp
        rwa [mul_assoc, inv_mul_cancel₀ hp.ne', mul_one, one_mul] at this
      calc W.valuation (a i) * W.valuation y ^ i < W.valuation y ^ (j - i) * W.valuation y ^ i :=
            mul_lt_mul_of_pos_right h3 (pow_pos hvy _)
        _ = W.valuation y ^ j := by rw [← pow_add, Nat.sub_add_cancel h.le]
    · calc W.valuation (a i) * W.valuation y ^ i ≤ 1 * W.valuation y ^ i := by
            gcongr; exact hmem i
        _ = W.valuation y ^ i := one_mul _
        _ < W.valuation y ^ j := pow_lt_pow_right_of_lt_one₀ hvy hy h
  have hjmem : j ∈ range (N + 1) := mem_range.2 (Nat.lt_succ_of_le hjspec.1)
  rw [← add_sum_erase _ _ hjmem] at hsum
  have hS := Valuation.map_sum_lt W.valuation (pow_ne_zero j hvy.ne') hbound
  have heq : a j * y ^ j = -∑ i ∈ (range (N + 1)).erase j, a i * y ^ i := eq_neg_of_add_eq_zero_left hsum
  have hv : W.valuation (a j * y ^ j) = W.valuation y ^ j := by
    rw [map_mul, map_pow, hjspec.2, one_mul]
  rw [heq, Valuation.map_neg] at hv
  exact absurd hv (ne_of_lt hS)

end G
end PadicSections

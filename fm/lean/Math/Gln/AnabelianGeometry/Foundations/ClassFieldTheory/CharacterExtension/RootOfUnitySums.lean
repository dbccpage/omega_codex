import Mathlib

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem sum_range_mul_rootOfUnity_pow_pow {R : Type} [Field R] (u v : R) (D : ℕ) (hD : 0 < D) (hvD : v ^ D = 1)
    (huv : ∀ r : ℕ, v ^ r = 1 → u ^ r = 1) (k : ℕ) :
    ∑ i ∈ Finset.range D, (u * v ^ i) ^ k = if v ^ k = 1 then (D : R) else 0 := by
  have hfin : IsOfFinOrder v := isOfFinOrder_iff_pow_eq_one.mpr ⟨D, hD, hvD⟩
  have hprim : IsPrimitiveRoot v (orderOf v) := IsPrimitiveRoot.orderOf v
  have : NeZero (orderOf v) := ⟨hfin.orderOf_pos.ne'⟩
  obtain ⟨j, -, hj⟩ := hprim.eq_pow_of_pow_eq_one (huv _ (pow_orderOf_eq_one v))
  have hterm : ∀ i, (u * v ^ i) ^ k = (v ^ k) ^ j * (v ^ k) ^ i := by
    intro i; rw [← hj]; ring
  simp only [hterm, ← Finset.mul_sum]
  split_ifs with h
  · simp [h]
  · have hw : (v ^ k) ^ D = 1 := by rw [← pow_mul, mul_comm, pow_mul, hvD, one_pow]
    rw [geom_sum_eq h, hw, sub_self, zero_div, mul_zero]

end FunctionFieldLFunctionRoots
end G
end PadicSections

import Mathlib

namespace PadicSections
namespace G

variable {E A : Type} [Field E] [Field A] [Algebra E A]

def EigenvalueResolvent (g : A ≃ₐ[E] A) (r : ℕ) (a ω : A) : A :=
  ∑ i ∈ Finset.range r, (ω⁻¹) ^ i * (g ^ i) a

theorem res_eigen (g : A ≃ₐ[E] A) {r : ℕ} (hr : 1 ≤ r) {a ω : A} (hω : ω ^ r = 1)
    (hgω : g ω = ω) (hra : (g ^ r) a = a) : g (EigenvalueResolvent g r a ω) = ω * EigenvalueResolvent g r a ω := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hω
  have hωn : (ω⁻¹) ^ n = ω := by
    rw [inv_pow, inv_eq_iff_eq_inv, eq_comm, inv_eq_of_mul_eq_one_right]
    rw [← pow_succ']; exact hω
  unfold EigenvalueResolvent
  rw [map_sum]
  have e1 : ∀ i, g ((ω⁻¹) ^ i * (g ^ i) a) = (ω⁻¹) ^ i * (g ^ (i + 1)) a := by
    intro i
    rw [map_mul, map_pow, map_inv₀, hgω, pow_succ', AlgEquiv.mul_apply]
  simp_rw [e1]
  rw [Finset.sum_range_succ, Finset.mul_sum, Finset.sum_range_succ', hra, hωn]
  simp only [pow_zero, one_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, show ω * ω⁻¹ ^ (i + 1) = ω⁻¹ ^ i by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hω0, one_mul]]

end G
end PadicSections

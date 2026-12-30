import Mathlib

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem mem_of_pow_mul_mem_of_lt {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (t u c : Ω) (μ q : ℕ)
    (hu : u ^ μ = t) (htn : t ≠ 0) (ht : O.valuation t < 1) (hunif : c ∉ O → (c * t)⁻¹ ∈ O) (hq : q < μ)
    (hqc : u ^ q * c ∈ O) : c ∈ O := by
  by_contra hc
  have h1 := hunif hc
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, map_mul] at h1
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_pow] at hqc
  have hc1 : 1 < O.valuation c := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hc
  have hcn : c ≠ 0 := fun h0 => hc (h0 ▸ O.zero_mem)
  have hct : O.valuation c * O.valuation t ≠ 0 := by
    rw [← map_mul, ne_eq, map_eq_zero]; exact mul_ne_zero hcn htn
  have hge : 1 ≤ O.valuation c * O.valuation t := by
    rw [inv_le_one₀ (zero_lt_iff.2 hct)] at h1; exact h1
  have ht0 : O.valuation t ≠ 0 := fun h0 => hct (by rw [h0, mul_zero])
  rw [← hu, map_pow] at ht ht0 hge
  have hu0 : O.valuation u ≠ 0 := fun h0 => ht0 (by rw [h0, zero_pow (by omega)])
  have hu1 : O.valuation u < 1 := by
    by_contra h; push Not at h
    exact absurd ht (not_lt.2 (one_le_pow₀ h))
  have hlt : O.valuation u ^ μ < O.valuation u ^ q :=
    pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 hu0) hu1 hq
  have hc0 : 0 < O.valuation c := lt_trans zero_lt_one hc1
  have : O.valuation c * O.valuation u ^ μ < O.valuation c * O.valuation u ^ q :=
    mul_lt_mul_of_pos_left hlt hc0
  have h2 : O.valuation c * O.valuation u ^ q ≤ 1 := by rw [mul_comm]; exact hqc
  exact absurd (lt_of_le_of_lt hge (lt_of_lt_of_le this h2)) (lt_irrefl 1)

end FunctionFieldLFunctionRoots₂
end G
end PadicSections

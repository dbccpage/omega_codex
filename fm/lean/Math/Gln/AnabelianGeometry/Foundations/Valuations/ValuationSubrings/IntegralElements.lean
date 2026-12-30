import Mathlib

noncomputable section

open Classical Polynomial

namespace PadicSections.G.IntegralMemValuationRing

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem mem_of_integral (R : ValuationSubring E) (S : IntermediateField k E)
    (hS : ∀ x ∈ S, x ∈ R) (z : E) (hz : IsIntegral S z) : z ∈ R := by
  by_contra hzR
  obtain ⟨p, hm, hp⟩ := hz
  have hv : 1 < R.valuation z := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hzR
  have hsum : z ^ p.natDegree =
      -∑ i ∈ Finset.range p.natDegree, (algebraMap S E (p.coeff i)) * z ^ i := by
    rw [hm.as_sum] at hp
    simp only [eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow] at hp
    linear_combination hp
  have h0 : R.valuation z ^ p.natDegree ≠ 0 := pow_ne_zero _ (ne_of_gt (zero_lt_one.trans hv))
  have hlt : R.valuation (∑ i ∈ Finset.range p.natDegree, (algebraMap S E (p.coeff i)) * z ^ i) <
      R.valuation z ^ p.natDegree := by
    apply Valuation.map_sum_lt _ h0
    intro i hi
    rw [map_mul, map_pow]
    have hc : R.valuation (algebraMap S E (p.coeff i)) ≤ 1 := by
      rw [ValuationSubring.valuation_le_one_iff]; exact hS _ (p.coeff i).2
    calc R.valuation (algebraMap S E (p.coeff i)) * R.valuation z ^ i ≤ 1 * R.valuation z ^ i :=
          by gcongr
      _ = R.valuation z ^ i := one_mul _
      _ < R.valuation z ^ p.natDegree := pow_lt_pow_right₀ hv (Finset.mem_range.mp hi)
  have := congrArg R.valuation hsum
  rw [Valuation.map_neg, map_pow] at this
  rw [← this] at hlt
  exact lt_irrefl _ hlt

end PadicSections.G.IntegralMemValuationRing

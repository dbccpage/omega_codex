module

public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaConstantRing.FrameJacobiansUnitIdeal

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Ring

theorem radical_of_integral_over_ideal_holds : RadicalOfIntegralOverIdeal := by
  rintro A _ J x ⟨p, hm, hc, he⟩
  refine ⟨p.natDegree, ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at he
  rw [eq_neg_of_add_eq_zero_right he]
  refine J.neg_mem (J.sum_mem fun i hi => J.mul_mem_right _ ?_)
  exact Ideal.pow_le_self (by simp at hi; omega) (hc i)

end AbcNumberFields.ThetaHeights.Ring

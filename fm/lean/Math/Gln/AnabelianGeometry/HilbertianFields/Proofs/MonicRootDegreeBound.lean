import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
open Polynomial

theorem monic_root_degree_bound : HilbertianFields.MonicRootDegreeBound := by
  intro S _ _ h ξ D hm hD hr
  by_contra hc
  have hc' : D < ξ.natDegree := not_le.1 hc
  have e : h.eval ξ = 0 := hr
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at e
  generalize h.natDegree = n at e
  rcases n with _ | n
  · rw [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero] at e
    exact one_ne_zero e
  have e' : ξ ^ (n + 1) = -∑ i ∈ Finset.range (n + 1), h.coeff i * ξ ^ i := eq_neg_of_add_eq_zero_right e
  have b : (∑ i ∈ Finset.range (n + 1), h.coeff i * ξ ^ i).natDegree ≤ D + n * ξ.natDegree :=
    natDegree_sum_le_of_forall_le _ _ fun i hi => natDegree_mul_le.trans (add_le_add (hD i)
      (natDegree_pow_le.trans (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))))
  have c : (ξ ^ (n + 1)).natDegree ≤ D + n * ξ.natDegree := by
    rw [e', natDegree_neg]
    exact b
  rw [natDegree_pow, add_mul, one_mul] at c
  omega

end HilbertianFields.HilbertianProofs

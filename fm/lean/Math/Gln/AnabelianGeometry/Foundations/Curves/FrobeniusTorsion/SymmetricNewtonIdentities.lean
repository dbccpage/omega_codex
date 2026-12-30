import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.Statements
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.ReversePolynomial

namespace PadicSections
namespace G
open Polynomial WeilBoundSetting

theorem map_univ_toList_get (s : Multiset ℂ) :
    (Finset.univ : Finset (Fin s.toList.length)).val.map s.toList.get = s := by
  rw [Fin.univ_def]
  erw [Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get, Multiset.coe_toList]

theorem sum_toList_get_pow (s : Multiset ℂ) (j : ℕ) :
    ∑ i : Fin s.toList.length, s.toList.get i ^ j = (s.map (· ^ j)).sum := by
  rw [Finset.sum_eq_multiset_sum]
  conv_rhs => rw [← map_univ_toList_get s, Multiset.map_map]
  rfl

theorem mul_esymm_eq_sum_antidiagonal_via_newton (s : Multiset ℂ) (k : ℕ) :
    (k : ℂ) * s.esymm k = (-1) ^ (k + 1) * ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k with x.1 < k,
      (-1) ^ x.1 * s.esymm x.1 * (s.map (· ^ x.2)).sum := by
  have h := congrArg (MvPolynomial.aeval s.toList.get)
    (MvPolynomial.mul_esymm_eq_sum (Fin s.toList.length) ℂ k)
  simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, map_univ_toList_get, MvPolynomial.psum,
    MvPolynomial.aeval_X, sum_toList_get_pow] at h
  exact h

theorem multiset_newton_identity_esymm (s : Multiset ℂ) (k : ℕ) :
    (k : ℂ) * ((-1) ^ k * s.esymm k) = -∑ i ∈ Finset.range k,
      (-1) ^ (k - 1 - i) * s.esymm (k - 1 - i) * (s.map (· ^ (i + 1))).sum := by
  have hS : (∑ x ∈ Finset.HasAntidiagonal.antidiagonal k with x.1 < k,
      (-1) ^ x.1 * s.esymm x.1 * (s.map (· ^ x.2)).sum) = ∑ i ∈ Finset.range k,
      (-1) ^ (k - 1 - i) * s.esymm (k - 1 - i) * (s.map (· ^ (i + 1))).sum := by
    rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      if_neg (lt_irrefl k), add_zero]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [if_pos (by omega), show k - (k - 1 - i) = i + 1 by omega]
  calc (k : ℂ) * ((-1) ^ k * s.esymm k) = (-1) ^ k * ((k : ℂ) * s.esymm k) := by ring
    _ = (-1) ^ k * (-1) ^ (k + 1) * _ := by rw [mul_esymm_eq_sum_antidiagonal_via_newton, hS, mul_assoc]
    _ = _ := by rw [← pow_add, Odd.neg_one_pow ⟨k, by ring⟩, neg_one_mul]

end G
end PadicSections

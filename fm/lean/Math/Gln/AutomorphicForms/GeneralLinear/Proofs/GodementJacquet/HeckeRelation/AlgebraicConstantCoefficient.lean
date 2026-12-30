import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.HeightsConstantTerms

open Polynomial
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GodementJacquet.MonicFactorAlgebraic

theorem main : GeneralLinearForms.GodementJacquet.St_nil := by
  intro R _ _ i l a A B hcard hA0 hB0 hsum
  set q : R[X] := ∑ j ∈ Finset.range (i + 1), C (A j) * X ^ (i - j) with hq
  set q' : R[X] := ∑ j ∈ Finset.range (l + 1), C (B j) * X ^ (l - j) with hq'
  set p : ℂ[X] := (a.map fun r => X + C r).prod with hp
  have hpm : p.Monic := monic_multiset_prod_of_monic _ _ fun r _ => monic_X_add_C r
  have hqm : q.Monic := by
    refine monic_of_degree_le i ?_ ?_
    · refine (degree_sum_le _ _).trans (Finset.sup_le fun j _ => ?_)
      exact (degree_C_mul_X_pow_le _ _).trans (by exact_mod_cast Nat.sub_le i j)
    · rw [hq, finset_sum_coeff, Finset.sum_eq_single 0]
      · rw [coeff_C_mul_X_pow, Nat.sub_zero, if_pos rfl, hA0]
      · intro j hj hj0
        rw [coeff_C_mul_X_pow, if_neg]
        have := Finset.mem_range.1 hj; omega
      · intro h; exact absurd (Finset.mem_range.2 (Nat.succ_pos i)) h
  have hprod : q * q' = p.map (algebraMap ℂ R) := by
    have e1 : q * q' = ∑ x ∈ Finset.range (i + 1) ×ˢ Finset.range (l + 1),
        C (A x.1 * B x.2) * X ^ (i + l - (x.1 + x.2)) := by
      rw [hq, hq', Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
      have h1 := Finset.mem_range.1 h1
      have h2 := Finset.mem_range.1 h2
      rw [C_mul, show i + l - (x.1 + x.2) = (i - x.1) + (l - x.2) by omega, pow_add]; ring
    have e2 : p = ∑ j ∈ Finset.range (i + l + 1), C (a.esymm j) * X ^ (i + l - j) := by
      rw [hp, Multiset.prod_X_add_C_eq_sum_esymm, hcard]
    rw [e1, e2, Polynomial.map_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 + x.2) (t := Finset.range (i + l + 1))
      (fun x hx => by
        obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
        have h1 := Finset.mem_range.1 h1
        have h2 := Finset.mem_range.1 h2
        exact Finset.mem_range.2 (by omega))]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ i + l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_C, ← hsum j hj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.1 hx).2]
  have hint : IsIntegral ℂ (q.coeff 0) := isIntegral_coeff_of_dvd p q hpm hqm ⟨q', hprod.symm⟩ 0
  have hc0 : q.coeff 0 = A i := by
    rw [hq, finset_sum_coeff, Finset.sum_eq_single i]
    · rw [coeff_C_mul_X_pow, Nat.sub_self, if_pos rfl]
    · intro j hj hji
      rw [coeff_C_mul_X_pow, if_neg]
      have := Finset.mem_range.1 hj; omega
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self i)) h
  rw [hc0] at hint
  obtain ⟨P, hPm, hP⟩ := hint
  exact ⟨P, hPm.ne_zero, hP⟩

end GeneralLinearForms.GodementJacquet.MonicFactorAlgebraic

import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {R L : Type} [CommRing R] [Field L] [Algebra R L]

theorem coeff_iterate_divX₃ (p : L[X]) (m j : ℕ) :
    ((divX)^[m] p).coeff j = p.coeff (j + m) := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', coeff_divX, ih]
    congr 1
    omega

theorem coeff_iterate_divX_subalgebra (S : Subalgebra R L) (p : S[X]) (m j : ℕ) :
    ((divX)^[m] p).coeff j = p.coeff (j + m) := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', coeff_divX, ih]
    congr 1
    omega

theorem degree_sub_X_pow_mul_iterate_divX_lt (S : Subalgebra R L) (p : S[X]) (m : ℕ) :
    (p - X ^ m * (divX)^[m] p).degree < (m : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_sub, coeff_X_pow_mul', if_pos hi, coeff_iterate_divX_subalgebra, Nat.sub_add_cancel hi,
    sub_self]

theorem isIntegral_mul_aeval_divX_iterate_of_succ (p : (integralClosure R L)[X]) (x : L) (hx : aeval x p = 0)
    (m : ℕ) (hz : IsIntegral R (x * aeval x ((divX)^[m + 1] p))) :
    IsIntegral R (x * aeval x ((divX)^[m] p)) := by
  set Q := (divX)^[m] p with hQ
  have hQ1 : (divX)^[m + 1] p = divX Q := Function.iterate_succ_apply' _ _ _
  rw [hQ1] at hz
  set z : integralClosure R L := ⟨x * aeval x (divX Q), hz⟩ with hzdef
  set b : integralClosure R L := Q.coeff 0 + z with hb
  set T : (integralClosure R L)[X] := p - X ^ m * Q with hT
  have hTdeg : T.degree < (m : WithBot ℕ) := degree_sub_X_pow_mul_iterate_divX_lt _ p m
  have hsplit : aeval x Q = algebraMap (integralClosure R L) L (Q.coeff 0) + x * aeval x (divX Q) := by
    have h := congrArg (aeval x) (divX_mul_X_add Q)
    rw [map_add, map_mul, aeval_X, aeval_C] at h
    rw [← h]; ring
  have hbL : algebraMap (integralClosure R L) L b = aeval x Q := by
    rw [hb, map_add, hsplit]; rfl
  have hgoal : x * aeval x Q = b • x := by
    rw [Algebra.smul_def, hbL, mul_comm]
  rw [hgoal]
  by_cases hb0 : b = 0
  · rw [hb0, zero_smul]; exact isIntegral_zero
  set r : (integralClosure R L)[X] := T + C b * X ^ m with hr
  have hr0 : aeval x r = 0 := by
    have h1 : aeval x p = aeval x T + x ^ m * aeval x Q := by
      rw [hT, map_sub, map_mul, map_pow, aeval_X]; ring
    rw [hx] at h1
    rw [hr, map_add, map_mul, aeval_C, map_pow, aeval_X, hbL]
    linear_combination (-1 : L) * h1
  have hlead : r.leadingCoeff = b := by
    have hdeg : T.degree < (C b * X ^ m).degree := by
      rw [degree_C_mul_X_pow m hb0]; exact hTdeg
    rw [hr, leadingCoeff_add_of_degree_lt hdeg, leadingCoeff_C_mul_X_pow]
  have hI : IsIntegral (integralClosure R L) (r.leadingCoeff • x) := isIntegral_leadingCoeff_smul r x hr0
  rw [hlead] at hI
  have hI' : IsIntegral (integralClosure R L) (algebraMap (integralClosure R L) L b * x) := by
    rw [← Algebra.smul_def]; exact hI
  rw [Algebra.smul_def]
  exact isIntegral_trans _ hI'

theorem isIntegral_mul_aeval_divX_iterate (p : (integralClosure R L)[X]) (x : L) (hx : aeval x p = 0) :
    ∀ m, IsIntegral R (x * aeval x ((divX)^[m] p)) := by
  have htop : ∀ j, IsIntegral R (x * aeval x ((divX)^[p.natDegree + 1 - j] p)) := by
    intro j
    induction j with
    | zero =>
      have h0 : (divX)^[p.natDegree + 1] p = 0 := by
        refine Polynomial.ext fun i => ?_
        rw [coeff_iterate_divX_subalgebra, coeff_zero]
        apply coeff_eq_zero_of_natDegree_lt; omega
      rw [Nat.sub_zero, h0, map_zero, mul_zero]; exact isIntegral_zero
    | succ j ih =>
      by_cases hj : j < p.natDegree + 1
      · have he : p.natDegree + 1 - j = (p.natDegree + 1 - (j + 1)) + 1 := by omega
        rw [he] at ih
        exact isIntegral_mul_aeval_divX_iterate_of_succ p x hx _ ih
      · have he : p.natDegree + 1 - (j + 1) = 0 := by omega
        have he' : p.natDegree + 1 - j = 0 := by omega
        rw [he]; rw [he'] at ih; exact ih
  intro m
  by_cases hm : m ≤ p.natDegree + 1
  · have := htop (p.natDegree + 1 - m)
    rwa [Nat.sub_sub_self hm] at this
  · have h0 : (divX)^[m] p = 0 := by
      refine Polynomial.ext fun i => ?_
      rw [coeff_iterate_divX_subalgebra, coeff_zero]
      apply coeff_eq_zero_of_natDegree_lt; omega
    rw [h0, map_zero, mul_zero]; exact isIntegral_zero

end G
end PadicSections

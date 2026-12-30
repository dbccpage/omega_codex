import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace CharpolyNewtonIdentities

open Polynomial

theorem jac {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n R[X]) :
    derivative M.det = ∑ i, (M.updateCol i (fun k => derivative (M k i))).det := by
  simp only [Matrix.det_apply]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp_rw [Units.smul_def]
  rw [map_zsmul, derivative_prod_finset, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Matrix.updateCol_apply, if_neg (Finset.ne_of_mem_erase hj)]
  · rw [Matrix.updateCol_apply, if_pos rfl]

theorem jacTr {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n R[X]) :
    derivative M.det = Matrix.trace (M.adjugate * M.map derivative) := by
  rw [jac]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem newtonRev {F : Type} [CommRing F] {n : Type} [Fintype n] [DecidableEq n]
    (A : Matrix n n F) (k : ℕ) (hk : 1 ≤ k) :
    (k : F) * A.charpolyRev.coeff k =
      ∑ m ∈ Finset.Icc 1 k, -(Matrix.trace (A ^ m)) * A.charpolyRev.coeff (k - m) := by
  set M : Matrix n n F[X] := 1 - (X : F[X]) • A.map C with hM
  have hP : A.charpolyRev = M.det := rfl
  set c := A.charpolyRev with hc
  set Q := M.adjugate with hQ
  have hMQ : M * Q = M.det • (1 : Matrix n n F[X]) := Matrix.mul_adjugate M
  have hent : ∀ a b, Q a b = M.det * (1 : Matrix n n F[X]) a b +
      X * ∑ t, C (A a t) * Q t b := by
    intro a b
    have h := congrFun (congrFun hMQ a) b
    simp only [hM, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.mul_apply, Matrix.map_apply] at h
    simp only [sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    rw [Finset.mul_sum]
    simp only [← mul_assoc] at h ⊢
    rw [← hP] at h ⊢
    rw [Matrix.one_apply]
    linear_combination h
  set q : ℕ → Matrix n n F := fun j => Q.map (fun p => p.coeff j) with hq
  have hq0 : q 0 = c.coeff 0 • (1 : Matrix n n F) := by
    ext a b
    simp only [hq, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hent a b, coeff_add, coeff_X_mul_zero, add_zero, ← hP, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hqs : ∀ j, q (j + 1) = c.coeff (j + 1) • (1 : Matrix n n F) + A * q j := by
    intro j
    ext a b
    simp only [hq, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
      Matrix.mul_apply]
    rw [hent a b, coeff_add, coeff_X_mul, finsetSum_coeff, ← hP, Matrix.one_apply,
      Matrix.one_apply]
    congr 1
    · split_ifs <;> simp
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [coeff_C_mul]
  have hqf : ∀ j, q j = ∑ i ∈ Finset.range (j + 1), c.coeff (j - i) • A ^ i := by
    intro j
    induction j with
    | zero => simp [hq0]
    | succ j ih =>
      rw [hqs, ih, Finset.sum_range_succ' _ (j + 1), Finset.mul_sum]
      simp only [Nat.sub_zero, pow_zero, add_comm (c.coeff (j + 1) • (1 : Matrix n n F))]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Matrix.mul_smul, ← pow_succ']
      congr 2
      have := Finset.mem_range.1 hi
      omega
  have hMd : M.map derivative = -(A.map C) := by
    ext a b
    simp only [hM, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.neg_apply, Matrix.one_apply]
    split_ifs <;> simp
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hder := congrArg (fun p => p.coeff j) (jacTr M)
  rw [coeff_derivative, ← hP, hMd, Matrix.mul_neg, Matrix.trace_neg, coeff_neg] at hder
  have htr : (Matrix.trace (Q * A.map C)).coeff j = Matrix.trace (q j * A) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, finsetSum_coeff, Matrix.map_apply,
      hq, coeff_mul_C]
  rw [htr, hqf, Finset.sum_mul, Matrix.trace_sum] at hder
  have hI : Finset.Icc 1 (j + 1) = (Finset.range (j + 1)).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h; exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [hI, Finset.sum_map]
  push_cast
  rw [mul_comm, hder, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Function.Embedding.coeFn_mk, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    ← pow_succ]
  have := Finset.mem_range.1 hi
  rw [show j + 1 - Nat.succ i = j - i by omega]
  ring


theorem newton_identity_charpoly_coeff_trace_pow (R : Type) [CommRing R] (n : ℕ) (A : Matrix (Fin n) (Fin n) R)
    (k : ℕ) (hk : k ≤ n) : (k : R) * A.charpoly.coeff (n - k) =
      -∑ i ∈ Finset.range k, A.charpoly.coeff (n - k + i + 1) * (A ^ (i + 1)).trace := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp
  have hdeg : A.charpoly.natDegree = n := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hc : ∀ m, m ≤ n → A.charpolyRev.coeff m = A.charpoly.coeff (n - m) := by
    intro m hm
    rw [← Matrix.reverse_charpoly, coeff_reverse, hdeg, revAt_le hm]
  have h := newtonRev A k hk1
  rw [hc k hk] at h
  rw [h, ← Finset.sum_neg_distrib]
  have hI : Finset.Icc 1 k = (Finset.range k).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h; exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [hI, Finset.sum_map]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
  rw [hc _ (by omega), show n - (k - (i + 1)) = n - k + i + 1 by omega]
  ring

end CharpolyNewtonIdentities
end G
end PadicSections

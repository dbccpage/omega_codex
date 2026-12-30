import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Amitsur

namespace ArtinSoluble.Newton

open Polynomial Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {B : Type} [CommRing B]

theorem derivative_det (A : Matrix n n B[X]) : derivative A.det = (A.adjugate * A.map derivative).trace := by
  have (i : n) : (A.adjugate * A.map derivative) i i = (A.updateCol i fun j => derivative (A j i)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  simp only [trace, diag, this, det_apply', derivative_sum, derivative_intCast_mul, derivative_prod_finset,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), updateCol_self]
  congr 2
  exact Finset.prod_congr rfl fun j hj => (updateCol_ne (Finset.ne_of_mem_erase hj)).symm

theorem newton (M : Matrix n n B) (k : ℕ) : M.charpolyRev.coeff (k + 1) * (k + 1) =
    -∑ i ∈ Finset.range (k + 1), M.charpolyRev.coeff (k - i) * (M ^ (i + 1)).trace := by
  let M' := (C : B →+* B[X]).mapMatrix M
  let A : Matrix n n B[X] := 1 - (X : B[X]) • M'
  let T (i : ℕ) : B[X] := (A.adjugate * M' ^ (i + 1)).trace
  have h0 : derivative M.charpolyRev = -T 0 := by
    have : A.map derivative = -M' := Matrix.ext fun i j => by by_cases h : i = j <;> simp [A, M', h, one_apply]
    exact (derivative_det A).trans (by simp [this, T])
  have h1 (i : ℕ) : T i = M.charpolyRev * C (M ^ (i + 1)).trace + X * T (i + 1) := by
    have h : A.adjugate * (1 - (X : B[X]) • M') = M.charpolyRev • 1 := adjugate_mul A
    have h := congrArg (fun z => (z * M' ^ (i + 1)).trace) h
    have h2 : (M' ^ (i + 1)).trace = C (M ^ (i + 1)).trace := by
      simp only [M', ← map_pow]
      exact (AddMonoidHom.map_trace _ _).symm
    simp only [mul_sub, sub_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, one_mul, trace_sub, trace_smul, mul_assoc,
      ← pow_succ', smul_eq_mul, h2] at h
    exact sub_eq_iff_eq_add.1 h
  have h2 (m : ℕ) : T 0 = ∑ i ∈ Finset.range m, X ^ i * (M.charpolyRev * C (M ^ (i + 1)).trace) + X ^ m * T m := by
    induction m with
    | zero => simp
    | succ m ih => rw [ih, h1 m, Finset.sum_range_succ]; ring
  rw [← coeff_derivative, h0, h2 (k + 1), coeff_neg, coeff_add, coeff_X_pow_mul', if_neg (by omega), add_zero,
    finsetSum_coeff]
  congr 1
  exact Finset.sum_congr rfl fun i hi => by
    rw [coeff_X_pow_mul', if_pos (Finset.mem_range_succ_iff.1 hi), coeff_mul_C]

theorem coeff_zero (M : Matrix n n B) : M.charpolyRev.coeff 0 = 1 := by simp [coeff_zero_eq_eval_zero]

theorem charpolyRev_eq [IsDomain B] [CharZero B] {M N : Matrix n n B} (h : ∀ k : ℕ, (M ^ k).trace = (N ^ k).trace) :
    M.charpolyRev = N.charpolyRev := by
  ext k
  induction k using Nat.strong_induction_on with | _ k ih =>
  rcases k with _ | k
  · rw [coeff_zero, coeff_zero]
  refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero k) ?_
  rw [newton, newton]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [h, ih _ (by omega)]

theorem coeff_mem (R : Subring B) (hR : ∀ (b : B) (k : ℕ), b * (k + 1) ∈ R → b ∈ R) {M : Matrix n n B}
    (h : ∀ k : ℕ, (M ^ k).trace ∈ R) (k : ℕ) : M.charpolyRev.coeff k ∈ R := by
  induction k using Nat.strong_induction_on with | _ k ih =>
  rcases k with _ | k
  · rw [coeff_zero]; exact one_mem _
  refine hR _ k ?_
  rw [newton]
  exact neg_mem (sum_mem fun i _ => mul_mem (ih _ (by omega)) (h _))

theorem isIntegral_coeff {A : Type} [CommRing A] [Algebra A B] {M : Matrix n n B} (h : IsIntegral A M) (k : ℕ) :
    IsIntegral A (M.charpolyRev.coeff k) := by
  obtain ⟨f, hf, h⟩ := h
  rw [← reverse_charpoly, coeff_reverse]
  refine isIntegral_coeff_of_dvd (f ^ Fintype.card n) _ (hf.pow _) M.charpoly_monic ?_ _
  have key (g : B[X]) : charmatrix M ∣ scalar n g - (C : B →+* B[X]).mapMatrix (aeval M g) := by
    induction g using Polynomial.induction_on with
    | C a => exact ⟨0, by simp [algebraMap_eq_diagonal]⟩
    | add a b ha hb => simpa only [map_add, add_sub_add_comm] using dvd_add ha hb
    | monomial m a ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ X]
      generalize C a * X ^ m = g at ih ⊢
      convert dvd_add (ih.mul_right (scalar n X)) (dvd_mul_right _ ((C : B →+* B[X]).mapMatrix (aeval M g))) using 1
      rw [← (scalar_commute X (fun _ => Commute.all _ _) _).eq]
      simp only [map_mul, aeval_X, charmatrix]
      noncomm_ring
  obtain ⟨Q, hQ⟩ := key (f.map (algebraMap A B))
  rw [aeval_map_algebraMap, aeval_def, h, map_zero, sub_zero] at hQ
  exact ⟨Q.det, by simpa [charpoly] using congrArg det hQ⟩

end ArtinSoluble.Newton

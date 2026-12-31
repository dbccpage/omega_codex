import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SolutionDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.GaloisDeformationChart
open Polynomial ArtinAllFields.EF.RankInduction₂

section Aux
variable {R : Type} [CommRing R] {m : Type} [Fintype m] [DecidableEq m]

private theorem derivative_det_eq (A : Matrix m m R[X]) :
    derivative A.det = ∑ i, (A.updateCol i fun r => derivative (A r i)).det := by
  simp only [Matrix.det_apply]
  rw [map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, map_zsmul, derivative_prod_finset, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
  congr 1
  · rw [Matrix.updateCol_self]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]

private theorem derivative_charpoly_eq (M : Matrix m m R) :
    derivative M.charpoly = (Matrix.charmatrix M).adjugate.trace := by
  rw [Matrix.charpoly, derivative_det_eq, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, ← Matrix.transpose_apply (Matrix.charmatrix M).adjugate i i,
    Matrix.adjugate_transpose, Matrix.adjugate_apply, Matrix.updateRow_transpose, Matrix.det_transpose]
  congr 2
  funext r
  by_cases hr : r = i
  · subst hr
    simp [Matrix.charmatrix_apply_eq]
  · simp [Matrix.charmatrix_apply_ne _ _ _ hr, Pi.single_eq_of_ne hr]

private theorem newton_charpoly (M : Matrix m m R) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ t : ℕ, ((Fintype.card m : R) - t) * M.charpoly.coeff t +
      ∑ i ∈ Finset.range L, M.charpoly.coeff (t + 1 + i) * (M ^ (i + 1)).trace = 0 := by
  set B : (Matrix m m R)[X] := matPolyEquiv (Matrix.charmatrix M).adjugate with hB
  have hmul : (X - C M) * B = M.charpoly.map (algebraMap R (Matrix m m R)) := by
    rw [hB, ← Matrix.matPolyEquiv_charmatrix, ← map_mul, Matrix.mul_adjugate, ← Matrix.charpoly,
      matPolyEquiv_smul_one]
  have htr : ∀ j, (B.coeff j).trace = M.charpoly.coeff (j + 1) * ((j : R) + 1) := by
    intro j
    rw [← coeff_derivative, derivative_charpoly_eq]
    simp [hB, Matrix.trace, matPolyEquiv_coeff_apply]
  have hrec : ∀ j, B.coeff j = M.charpoly.coeff (j + 1) • (1 : Matrix m m R) + M * B.coeff (j + 1) := by
    intro j
    have e := congrArg (fun f => f.coeff (j + 1)) hmul
    simp only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_map, Algebra.algebraMap_eq_smul_one] at e
    exact sub_eq_iff_eq_add.mp e
  have hexp : ∀ k j, B.coeff j =
      (∑ i ∈ Finset.range k, M.charpoly.coeff (j + 1 + i) • M ^ i) + M ^ k * B.coeff (j + k) := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [ih j, Finset.sum_range_succ, hrec (j + k), mul_add, mul_smul_comm, mul_one, ← mul_assoc,
        ← pow_succ]
      simp only [show j + 1 + k = j + (k + 1) by omega, show j + k + 1 = j + (k + 1) by omega, add_assoc]
  refine ⟨B.natDegree + 1, fun L hL t => ?_⟩
  have hfin : ∀ j, B.coeff j = ∑ i ∈ Finset.range (L + 1), M.charpoly.coeff (j + 1 + i) • M ^ i := by
    intro j
    have h0 : B.coeff (j + (L + 1)) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hexp (L + 1) j, h0, mul_zero, add_zero]
  cases t with
  | zero =>
    have e := congrArg (fun f => (f.coeff 0).trace) hmul
    simp only [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, coeff_map, Algebra.algebraMap_eq_smul_one,
      zero_sub, Matrix.trace_neg, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at e
    have h0 : B.coeff (0 + L) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hexp L 0, h0, mul_zero, add_zero, Finset.mul_sum, Matrix.trace_sum] at e
    simp only [mul_smul_comm, ← pow_succ', Matrix.trace_smul, smul_eq_mul] at e
    simp only [Nat.cast_zero, sub_zero]
    linear_combination -e
  | succ j =>
    have e := htr j
    rw [hfin j, Matrix.trace_sum, Finset.sum_range_succ'] at e
    simp only [Matrix.trace_smul, smul_eq_mul, pow_zero, Matrix.trace_one, add_zero] at e
    have hs : ∑ i ∈ Finset.range L, M.charpoly.coeff (j + 1 + (i + 1)) * (M ^ (i + 1)).trace =
        ∑ i ∈ Finset.range L, M.charpoly.coeff (j + 1 + 1 + i) * (M ^ (i + 1)).trace :=
      Finset.sum_congr rfl fun i _ => by rw [show j + 1 + (i + 1) = j + 1 + 1 + i by omega]
    rw [hs] at e
    push_cast
    linear_combination e

private theorem charpoly_eq_of_trace_pow (hz : ∀ k : ℕ, 0 < k → k ≤ Fintype.card m → (k : R) ∈ nonZeroDivisors R)
    (M N : Matrix m m R) (h : ∀ k : ℕ, k < Fintype.card m → (M ^ (k + 1)).trace = (N ^ (k + 1)).trace) :
    M.charpoly = N.charpoly := by
  nontriviality R
  obtain ⟨L₁, h₁⟩ := newton_charpoly M
  obtain ⟨L₂, h₂⟩ := newton_charpoly N
  have big : ∀ (A : Matrix m m R) (t : ℕ), Fintype.card m < t → A.charpoly.coeff t = 0 := fun A t ht =>
    coeff_eq_zero_of_natDegree_lt (by rwa [Matrix.charpoly_natDegree_eq_dim])
  have main : ∀ d t : ℕ, Fintype.card m ≤ t + d → M.charpoly.coeff t = N.charpoly.coeff t := by
    intro d
    induction d with
    | zero =>
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | ht'
      · have hM := (M.charpoly_monic).coeff_natDegree
        have hN := (N.charpoly_monic).coeff_natDegree
        rw [Matrix.charpoly_natDegree_eq_dim] at hM hN
        rw [add_zero] at *
        simp_all
      · rw [big M t (by omega), big N t (by omega)]
    | succ d ih =>
      intro t ht
      by_cases htd : Fintype.card m ≤ t + d
      · exact ih t htd
      · have hs : ∑ i ∈ Finset.range (max L₁ L₂), M.charpoly.coeff (t + 1 + i) * (M ^ (i + 1)).trace =
            ∑ i ∈ Finset.range (max L₁ L₂), N.charpoly.coeff (t + 1 + i) * (N ^ (i + 1)).trace := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ih (t + 1 + i) (by omega)]
          by_cases hi : t + 1 + i ≤ Fintype.card m
          · rw [h i (by omega)]
          · rw [big N _ (by omega), zero_mul, zero_mul]
        have e₁ := h₁ _ (le_max_left L₁ L₂) t
        have e₂ := h₂ _ (le_max_right L₁ L₂) t
        rw [hs] at e₁
        rw [← Nat.cast_sub (by omega : t ≤ Fintype.card m)] at e₁ e₂
        have e : (M.charpoly.coeff t - N.charpoly.coeff t) * ((Fintype.card m - t : ℕ) : R) = 0 := by
          linear_combination e₁ - e₂
        exact sub_eq_zero.mp
          ((mul_right_mem_nonZeroDivisors_eq_zero_iff (hz _ (by omega) (by omega))).mp e)
  ext t
  exact main (Fintype.card m) t (by omega)

private theorem exists_companion {d : ℕ} (Q : R[X]) (hQ : Q.Monic) (hd : Q.natDegree = d) :
    ∃ A : Matrix (Fin d) (Fin d) R, A.charpoly = Q ∧ ∀ k : ℕ,
      ((1 + A) ^ k).trace = ∑ i : Fin d, ((X ^ i.1 * (1 + X) ^ k) %ₘ Q).coeff i := by
  nontriviality R
  subst hd
  set b := AdjoinRoot.powerBasisAux' hQ
  have hrepr : ∀ (f : R[X]) (i : Fin Q.natDegree), b.repr (AdjoinRoot.mk Q f) i = (f %ₘ Q).coeff i := by
    intro f i
    simp [b, AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  have hb : ∀ i : Fin Q.natDegree, b i = AdjoinRoot.mk Q (X ^ i.1) := by
    intro i
    refine b.repr.injective (Finsupp.ext fun j => ?_)
    rw [hrepr, b.repr_self, (modByMonic_eq_self_iff hQ).mpr, coeff_X_pow, Finsupp.single_apply]
    · simp [Fin.ext_iff, eq_comm]
    · rw [degree_X_pow, degree_eq_natDegree hQ.ne_zero]
      exact_mod_cast i.2
  refine ⟨Algebra.leftMulMatrix b (AdjoinRoot.root Q), ?_, fun k => ?_⟩
  · set P := (Algebra.leftMulMatrix b (AdjoinRoot.root Q)).charpoly with hP
    have h0 : aeval (AdjoinRoot.root Q) P = 0 := by
      refine Algebra.leftMulMatrix_injective b ?_
      rw [← aeval_algHom_apply, map_zero, hP]
      exact Matrix.aeval_self_charpoly _
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero] at h0
    refine eq_of_monic_of_dvd_of_natDegree_le hQ (Matrix.charpoly_monic _) h0 ?_
    rw [hP, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · have e : ((1 + Algebra.leftMulMatrix b (AdjoinRoot.root Q)) ^ k) =
        Algebra.leftMulMatrix b (AdjoinRoot.mk Q ((1 + X) ^ k)) := by
      simp [AdjoinRoot.mk_X]
    rw [e, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hb, ← map_mul, hrepr, mul_comm]

end Aux

theorem charpoly_coeff_eq {R : Type} [CommRing R] {n : ℕ}
    (hz : ∀ k : ℕ, 0 < k → k ≤ n + 1 → (k : R) ∈ nonZeroDivisors R)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (a : Fin (n + 1) → R)
    (h : ∀ k : ℕ, k ≤ n → (M ^ (k + 1)).trace =
      ∑ i : Fin (n + 1), ((X ^ i.1 * (1 + X) ^ (k + 1)) %ₘ (X ^ (n + 1) + poly a)).coeff i) :
    ∀ i : Fin (n + 1), (M - 1).charpoly.coeff i = a i := by
  intro i
  nontriviality R
  set Q : R[X] := X ^ (n + 1) + poly a with hQdef
  have hdeg : (poly a).degree < ((n + 1 : ℕ) : WithBot ℕ) := degree_sum_fin_lt a
  have hQ : Q.Monic := monic_X_pow_add hdeg
  have hnd : Q.natDegree = n + 1 := natDegree_eq_of_degree_eq_some <| by
    rw [hQdef, degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  obtain ⟨A, hA, htr⟩ := exists_companion Q hQ hnd
  have hchar : M.charpoly = (1 + A).charpoly := by
    refine charpoly_eq_of_trace_pow (fun k hk hk' => hz k hk (by simpa using hk')) M (1 + A) fun k hk => ?_
    rw [htr, h k (by simpa [Nat.lt_succ_iff] using hk)]
  have key : (M - 1).charpoly = Q := by
    rw [← hA]
    have e1 := Matrix.charpoly_sub_scalar M 1
    have e2 := Matrix.charpoly_sub_scalar (1 + A) 1
    rw [map_one] at e1 e2
    rw [e1, hchar, ← e2, add_sub_cancel_left]
  rw [key, hQdef, coeff_add, coeff_X_pow, if_neg (Nat.ne_of_lt i.2), zero_add, poly, finsetSum_coeff]
  simp [coeff_C_mul, coeff_X_pow, ← Fin.ext_iff]

end ArtinAllFieldsProofs.GaloisDeformationChart

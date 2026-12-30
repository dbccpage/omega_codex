import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.PowerSumCharpoly
open Polynomial Matrix Finset

variable {R : Type} [CommRing R] {n : ℕ}

theorem modByMonic_mul_left_cong {Q : R[X]} (hQ : Q.Monic) (f g : R[X]) :
    ((f %ₘ Q) * g) %ₘ Q = (f * g) %ₘ Q := by
  refine modByMonic_eq_of_dvd_sub hQ ⟨-(f /ₘ Q) * g, ?_⟩
  linear_combination g * (modByMonic_add_div f Q)

theorem coeff_mul_divByMonic_pow [Nontrivial R] {Q : R[X]} (hQ : Q.Monic) (hd : Q.natDegree = n + 1)
    (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    ((X ^ j * (Q /ₘ X ^ (i + 1))) %ₘ Q).coeff n = if j = i then 1 else 0 := by
  set b := Q /ₘ X ^ (i + 1)
  set l := Q %ₘ X ^ (i + 1)
  have e : l + X ^ (i + 1) * b = Q := modByMonic_add_div Q _
  have hl (m : ℕ) (h : i + 1 ≤ m) : l.coeff m = 0 :=
    coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt Q (monic_X_pow _)).trans_le
      (by rw [degree_X_pow]; exact_mod_cast h))
  have hb (m : ℕ) : b.coeff m = Q.coeff (i + 1 + m) := by
    rw [← e, coeff_add, hl _ (by omega), zero_add, coeff_X_pow_mul', if_pos (by omega)]
    congr 1; omega
  have hQd : Q.degree = ((n + 1 : ℕ) : WithBot ℕ) := by rw [degree_eq_natDegree hQ.ne_zero, hd]
  have hQz (m : ℕ) (h : n + 1 < m) : Q.coeff m = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rcases le_or_gt j i with h | h
  · rw [(modByMonic_eq_self_iff hQ).2]
    · rw [coeff_X_pow_mul', if_pos hj, hb]
      split_ifs with hji
      · rw [show i + 1 + (n - j) = n + 1 by omega, ← hd]; exact hQ.coeff_natDegree
      · exact hQz _ (by omega)
    · rw [hQd, degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_X_pow_mul']
      split_ifs
      · rw [hb]; exact hQz _ (by omega)
      · rfl
  · obtain ⟨c, rfl⟩ : ∃ c, j = c + (i + 1) := ⟨j - (i + 1), by omega⟩
    have : (X ^ (c + (i + 1)) * b) %ₘ Q = (-(X ^ c * l)) %ₘ Q :=
      modByMonic_eq_of_dvd_sub hQ ⟨X ^ c, by linear_combination X ^ c * e⟩
    rw [this, (modByMonic_eq_self_iff hQ).2, coeff_neg, coeff_X_pow_mul', if_pos (by omega),
      hl _ (by omega), neg_zero, if_neg (by omega)]
    rw [hQd, degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_neg, coeff_X_pow_mul', if_pos (by omega), hl _ (by omega), neg_zero]

theorem sum_coeff_eq_coeff_derivative [Nontrivial R] {Q : R[X]} (hQ : Q.Monic) (hd : Q.natDegree = n + 1) (q : R[X]) :
    ∑ i : Fin (n + 1), ((X ^ i.1 * q) %ₘ Q).coeff i = ((q * derivative Q) %ₘ Q).coeff n := by
  have dual (f : R[X]) (hf : ∀ m, n < m → f.coeff m = 0) (i : ℕ) (hi : i ≤ n) :
      ((f * (Q /ₘ X ^ (i + 1))) %ₘ Q).coeff n = f.coeff i := by
    have hf' : f.natDegree < n + 1 := by
      have := natDegree_le_iff_coeff_eq_zero.2 hf
      omega
    conv_lhs => rw [f.as_sum_range' (n + 1) hf']
    rw [Finset.sum_mul, ← modByMonicHom_apply, map_sum, finset_sum_coeff, Finset.sum_eq_single i]
    · rw [← C_mul_X_pow_eq_monomial, mul_assoc, C_mul', map_smul, coeff_smul, modByMonicHom_apply,
        coeff_mul_divByMonic_pow hQ hd i i hi hi, if_pos rfl, smul_eq_mul, mul_one]
    · intro j hj hji
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, C_mul', map_smul, coeff_smul, modByMonicHom_apply,
        coeff_mul_divByMonic_pow hQ hd i j hi (by simpa [Nat.lt_succ_iff] using hj), if_neg hji, smul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have euler : derivative Q = ∑ i : Fin (n + 1), X ^ i.1 * (Q /ₘ X ^ (i.1 + 1)) := by
    ext m
    rw [coeff_derivative, finset_sum_coeff]
    have hb (i : ℕ) (k : ℕ) : (Q /ₘ X ^ (i + 1)).coeff k = Q.coeff (i + 1 + k) := by
      conv_rhs => rw [← modByMonic_add_div Q (X ^ (i + 1))]
      rw [coeff_add, coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt Q (monic_X_pow _)).trans_le
        (by rw [degree_X_pow]; exact_mod_cast (by omega : i + 1 ≤ i + 1 + k))), zero_add, coeff_X_pow_mul',
        if_pos (by omega)]
      congr 1; omega
    rcases le_or_gt m n with h | h
    · have hterm (i : ℕ) : (X ^ i * (Q /ₘ X ^ (i + 1))).coeff m = if i ≤ m then Q.coeff (m + 1) else 0 := by
        rw [coeff_X_pow_mul']
        split_ifs with hi
        · rw [hb]; congr 1; omega
        · rfl
      simp only [hterm]
      rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ m then Q.coeff (m + 1) else 0), ← Finset.sum_filter]
      have : (Finset.range (n + 1)).filter (fun i => i ≤ m) = Finset.range (m + 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < m + 1), zero_mul]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [coeff_X_pow_mul']
      split_ifs
      · rw [hb]; exact coeff_eq_zero_of_natDegree_lt (by omega)
      · rfl
  rw [euler, Finset.mul_sum, ← modByMonicHom_apply, map_sum, finset_sum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [modByMonicHom_apply, ← dual _ (fun m hm => coeff_eq_zero_of_degree_lt
    ((degree_modByMonic_lt _ hQ).trans_le (by rw [degree_eq_natDegree hQ.ne_zero, hd]; exact_mod_cast hm))) i.1 (by omega),
    modByMonic_mul_left_cong hQ, mul_comm (X ^ i.1) q, mul_assoc]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R)

theorem derivative_charpoly : derivative A.charpoly = (adjugate (charmatrix A)).trace := by
  set M := charmatrix A with hMdef
  have hM (a b : ι) : derivative (M a b) = if a = b then 1 else 0 := by
    rw [hMdef, charmatrix_apply, map_sub, derivative_C, sub_zero]
    rcases eq_or_ne a b with rfl | h <;> simp [*]
  rw [Matrix.charpoly, ← hMdef, det_apply', map_sum]
  have hadj (j : ι) : adjugate M j j =
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : R[X]) * if σ j = j then ∏ i ∈ univ.erase j, M (σ i) i else 0 := by
    rw [adjugate_apply, det_apply']
    refine Finset.sum_congr rfl fun σ _ => congrArg _ ?_
    split_ifs with h
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), h, updateRow_self, Pi.single_eq_same, one_mul]
      refine Finset.prod_congr rfl fun i hi => congrFun (updateRow_ne ?_) i
      intro e; exact Finset.ne_of_mem_erase hi (σ.injective (e.trans h.symm))
    · refine Finset.prod_eq_zero (Finset.mem_univ (σ.symm j)) ?_
      rw [σ.apply_symm_apply, updateRow_self, Pi.single_eq_of_ne]
      intro e; apply h; have := σ.apply_symm_apply j; rwa [e] at this
  simp only [Matrix.trace, Matrix.diag, hadj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [derivative_intCast_mul, derivative_prod_finset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hM]
  split_ifs <;> simp

theorem exists_factor (q : R[X]) :
    ∃ H : Matrix ι ι R[X], charmatrix A * H = q • (1 : Matrix ι ι R[X]) - (aeval A q).map C := by
  set f : Matrix ι ι R →+* Matrix ι ι R[X] := (C : R →+* R[X]).mapMatrix
  have hM : charmatrix A = (X : R[X]) • (1 : Matrix ι ι R[X]) - f A := by
    ext a b : 1
    rcases eq_or_ne a b with rfl | h <;> simp [f, charmatrix_apply, *]
  show ∃ H : Matrix ι ι R[X], charmatrix A * H = q • (1 : Matrix ι ι R[X]) - f (aeval A q)
  induction q using Polynomial.induction_on with
  | C a =>
    refine ⟨0, ?_⟩
    ext a' b' : 1
    rcases eq_or_ne a' b' with rfl | h <;> simp [f, Matrix.algebraMap_matrix_apply, *]
  | add g h hg hh =>
    obtain ⟨G, hg⟩ := hg; obtain ⟨H, hh⟩ := hh
    exact ⟨G + H, by rw [mul_add, hg, hh, map_add, map_add, add_smul]; abel⟩
  | monomial k a hk =>
    obtain ⟨H, hk⟩ := hk
    set g := C a * X ^ k
    refine ⟨(X : R[X]) • H + f (aeval A g), ?_⟩
    have hc : f A * f (aeval A g) = f (aeval A g) * f A := by
      have := congrArg (aeval A) (mul_comm X g)
      rw [map_mul (aeval A) X g, map_mul (aeval A) g X, aeval_X] at this
      rw [← map_mul, ← map_mul, this]
    rw [show C a * X ^ (k + 1) = g * X by rw [pow_succ, ← mul_assoc], map_mul (aeval A) g X, aeval_X, map_mul f, mul_add,
      Matrix.mul_smul, hk, hM, sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul, hc, mul_comm g X]
    abel

theorem trace_aeval_eq [Nontrivial R] (hι : Fintype.card ι = n + 1) (q : R[X]) :
    ((q * derivative A.charpoly) %ₘ A.charpoly).coeff n = (aeval A q).trace := by
  set M := charmatrix A with hMdef
  set N := adjugate M
  obtain ⟨H, hH⟩ := exists_factor A q
  have hχ : A.charpoly.Monic := A.charpoly_monic
  have hd : A.charpoly.natDegree = n + 1 := by rw [charpoly_natDegree_eq_dim, hι]
  have h1 : A.charpoly • H = q • N - N * (aeval A q).map C := by
    calc A.charpoly • H = (N * M) * H := by rw [adjugate_mul, smul_mul_assoc, one_mul]; rfl
      _ = N * (q • (1 : Matrix ι ι R[X]) - (aeval A q).map C) := by rw [Matrix.mul_assoc, hH]
      _ = _ := by rw [mul_sub, Matrix.mul_smul, mul_one]
  have h2 : q * derivative A.charpoly - (N * (aeval A q).map C).trace = A.charpoly * H.trace := by
    rw [← smul_eq_mul (a := A.charpoly), ← trace_smul, h1, trace_sub, trace_smul, smul_eq_mul, derivative_charpoly]
  rw [modByMonic_eq_of_dvd_sub hχ ⟨_, h2⟩]
  haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  set P := matPolyEquiv N
  have hP : P * (X - C A) = A.charpoly.map (algebraMap R (Matrix ι ι R)) := by
    rw [← matPolyEquiv_charmatrix, ← map_mul, adjugate_mul]
    exact matPolyEquiv_smul_one _
  have hm : (A.charpoly.map (algebraMap R (Matrix ι ι R))).Monic := hχ.map _
  have hlead : P.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul_monic (monic_X_sub_C A), hP]; exact hm
  have hdeg : P.natDegree = n := by
    have := congrArg natDegree hP
    rw [natDegree_mul' (by rw [hlead, (monic_X_sub_C A).leadingCoeff, one_mul]; exact one_ne_zero),
      natDegree_X_sub_C, hχ.natDegree_map, hd] at this
    omega
  have hN (a b : ι) (m : ℕ) (h : n < m) : (N a b).coeff m = 0 := by
    rw [← matPolyEquiv_coeff_apply, coeff_eq_zero_of_natDegree_lt (show P.natDegree < m by omega)]; rfl
  rw [(modByMonic_eq_self_iff hχ).2]
  · have hn : P.coeff n = 1 := by rw [← hdeg]; exact hlead
    have hN' (a b : ι) : (N a b).coeff n = (1 : Matrix ι ι R) a b := by
      rw [← matPolyEquiv_coeff_apply]; exact congrFun (congrFun hn a) b
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, finset_sum_coeff, coeff_mul_C, hN']
    simp [one_apply]
  · rw [degree_eq_natDegree hχ.ne_zero, hd, degree_lt_iff_coeff_zero]
    intro m hm
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, finset_sum_coeff, coeff_mul_C]
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [hN a b m (by omega), zero_mul]

theorem sum_coeff_charpoly (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (q : R[X]) :
    ∑ i : Fin (n + 1), ((X ^ i.1 * q) %ₘ A.charpoly).coeff i = (aeval A q).trace := by
  nontriviality R
  rw [sum_coeff_eq_coeff_derivative A.charpoly_monic (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin]),
    trace_aeval_eq A (Fintype.card_fin _)]

end ArtinAllFieldsProofs.PowerSumCharpoly

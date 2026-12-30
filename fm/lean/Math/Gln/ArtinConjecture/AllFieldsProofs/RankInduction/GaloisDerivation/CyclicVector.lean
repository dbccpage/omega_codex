import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.GaloisDerivation.KrylovMatrix
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.CyclicVectorKrylov
open Polynomial ArtinAllFields.EF.RankInduction₂ Matrix

variable {n : ℕ}

theorem exists_cyclic {L : Type} [Field L] (T : Matrix (Fin (n + 1)) (Fin (n + 1)) L)
    (htri : T.BlockTriangular id) (hinj : Function.Injective fun i => T i i) :
    ∃ w : Fin (n + 1) → L, (krylovMatrix₄ T w).det ≠ 0 := by
  have hev : ∀ j, ∃ w : Fin (n + 1) → L, w ≠ 0 ∧ T *ᵥ w = T j j • w := by
    intro j
    have hdet : (T - T j j • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) L)).det = 0 := by
      rw [Matrix.det_of_isUpperTriangular]
      · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      · intro i k h
        have hik : i ≠ k := (ne_of_lt h).symm
        simp [htri h, hik]
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    refine ⟨w, hw0, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw
    exact hw
  choose w hw0 hw using hev
  have hli : LinearIndependent L w :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' T) (fun j => T j j) hinj w
      (fun j => Module.End.hasEigenvector_iff.mpr
        ⟨Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.toLin'_apply]; exact hw j), hw0 j⟩)
  set W : Matrix (Fin (n + 1)) (Fin (n + 1)) L := Matrix.of fun i j => w j i with hWdef
  have hW : W.det ≠ 0 := by
    have hcol : W.col = w := by ext j i; rfl
    have hu : IsUnit W := Matrix.linearIndependent_cols_iff_isUnit.mp (hcol ▸ hli)
    exact ((Matrix.isUnit_iff_isUnit_det W).mp hu).ne_zero
  refine ⟨∑ j, w j, ?_⟩
  have hpow : ∀ j (l : ℕ), T ^ l *ᵥ w j = (T j j) ^ l • w j := by
    intro j l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hw, smul_smul]
      congr 1
      ring
  have hK : krylovMatrix₄ T (∑ j, w j) = W * Matrix.vandermonde (fun j => T j j) := by
    ext i l
    simp only [krylovMatrix₄, Matrix.of_apply, Matrix.mulVec_sum, hpow, Matrix.mul_apply, hWdef,
      Matrix.vandermonde_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hK, Matrix.det_mul]
  exact mul_ne_zero hW (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)

theorem exists_krylov_det_ne_zero {K : Type} [CommRing K] [IsDomain K] [Infinite K] {L : Type} [Field L]
    (f : K →+* L) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (htri : (B.map f).BlockTriangular id)
    (hinj : Function.Injective fun i => f (B i i)) : ∃ x : Fin (n + 1) → K, (krylovMatrix₄ B x).det ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_cyclic (B.map f) htri (by simpa using hinj)
  set p : MvPolynomial (Fin (n + 1)) K := (krylovMatrix₄ (B.map MvPolynomial.C) MvPolynomial.X).det with hpdef
  have hev : ∀ {S : Type} [CommRing S] (φ : MvPolynomial (Fin (n + 1)) K →+* S),
      φ p = (krylovMatrix₄ ((B.map MvPolynomial.C).map φ) (φ ∘ MvPolynomial.X)).det := by
    intro S _ φ
    rw [hpdef, RingHom.map_det, RingHom.mapMatrix_apply, krylov_map]
  have hp : p ≠ 0 := by
    intro h0
    apply hw
    have := hev (MvPolynomial.eval₂Hom f w)
    rw [h0, map_zero] at this
    have e1 : (B.map MvPolynomial.C).map (MvPolynomial.eval₂Hom f w) = B.map f := by
      ext i j; simp
    have e2 : (MvPolynomial.eval₂Hom f w) ∘ MvPolynomial.X = w := by
      ext i; simp
    rw [e1, e2] at this
    exact this.symm
  by_contra hall
  push Not at hall
  apply hp
  apply MvPolynomial.funext
  intro x
  rw [hev (MvPolynomial.eval x), map_zero]
  have e1 : (B.map MvPolynomial.C).map (MvPolynomial.eval x) = B := by ext i j; simp
  have e2 : (MvPolynomial.eval x) ∘ MvPolynomial.X = x := by ext i; simp
  rw [e1, e2]
  exact hall x

theorem mul_diag_of_blockTriangular {L : Type} [CommRing L] {S U : Matrix (Fin (n + 1)) (Fin (n + 1)) L}
    (hS : S.BlockTriangular id) (hU : U.BlockTriangular id) (i : Fin (n + 1)) :
    (S * U) i i = S i i * U i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hS h, zero_mul]
    · rw [hU h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pow_diag_of_blockTriangular {L : Type} [CommRing L] {S : Matrix (Fin (n + 1)) (Fin (n + 1)) L}
    (hS : S.BlockTriangular id) (k : ℕ) (i : Fin (n + 1)) : (S ^ k) i i = S i i ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_diag_of_blockTriangular (hS.pow k) hS, ih, pow_succ]

theorem det_hankelDet_ne_zero {L : Type} [Field L] (T : Matrix (Fin (n + 1)) (Fin (n + 1)) L)
    (htri : T.BlockTriangular id) (hunit : ∀ i, T i i ≠ 0) (hinj : Function.Injective fun i => T i i) :
    (Matrix.of fun k l : Fin (n + 1) => (T ^ ((k : ℕ) + 1) * (T - 1) ^ (l : ℕ)).trace).det ≠ 0 := by
  have hT1 : (T - 1).BlockTriangular id := htri.sub Matrix.blockTriangular_one
  have hH : (Matrix.of fun k l : Fin (n + 1) => (T ^ ((k : ℕ) + 1) * (T - 1) ^ (l : ℕ)).trace) =
      (Matrix.vandermonde fun i => T i i).transpose * Matrix.diagonal (fun i => T i i) *
        Matrix.vandermonde (fun i => T i i - 1) := by
    ext k l
    simp only [Matrix.of_apply, Matrix.trace, Matrix.diag]
    simp only [mul_diag_of_blockTriangular (htri.pow _) (hT1.pow _), pow_diag_of_blockTriangular htri, pow_diag_of_blockTriangular hT1,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.diagonal_apply,
      Matrix.sub_apply, Matrix.one_apply_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hH, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  refine mul_ne_zero (mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
    (Finset.prod_ne_zero_iff.mpr fun i _ => hunit i)) (Matrix.det_vandermonde_ne_zero_iff.mpr ?_)
  intro i j h
  exact hinj (sub_left_injective h)

end ArtinAllFieldsProofs.CyclicVectorKrylov

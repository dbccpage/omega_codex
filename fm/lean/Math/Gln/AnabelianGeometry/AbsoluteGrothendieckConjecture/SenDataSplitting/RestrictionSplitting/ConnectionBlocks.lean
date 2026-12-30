import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Defs

namespace AbsoluteGrothendieck.W71.Ti
open AbsoluteGrothendieck.SenModuleBundle.Stmt
noncomputable section

variable {A : Type*} [CommRing A] {R : ℕ}

theorem senBlockIdempotent_castAdd_castAdd (s : A) (T C : Matrix (Fin R) (Fin R) A) (i j : Fin R) :
    senBlockIdempotent s T C (Fin.castAdd R i) (Fin.castAdd R j) = T i j := by
  simp only [senBlockIdempotent, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
theorem senBlockIdempotent_castAdd_natAdd (s : A) (T C : Matrix (Fin R) (Fin R) A) (i j : Fin R) :
    senBlockIdempotent s T C (Fin.castAdd R i) (Fin.natAdd R j) = (s • (1 : Matrix (Fin R) (Fin R) A)) i j := by
  simp only [senBlockIdempotent, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
theorem senBlockIdempotent_natAdd_castAdd (s : A) (T C : Matrix (Fin R) (Fin R) A) (i j : Fin R) :
    senBlockIdempotent s T C (Fin.natAdd R i) (Fin.castAdd R j) = C i j := by
  simp only [senBlockIdempotent, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
theorem e_nn (s : A) (T C : Matrix (Fin R) (Fin R) A) (i j : Fin R) :
    senBlockIdempotent s T C (Fin.natAdd R i) (Fin.natAdd R j) = (1 - T) i j := by
  simp only [senBlockIdempotent, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

theorem smul_one_mulVec (s : A) (v : Fin R → A) (i : Fin R) :
    ∑ k, (s • (1 : Matrix (Fin R) (Fin R) A)) i k * v k = s * v i := by
  simp [Matrix.smul_apply, Matrix.one_apply]

theorem e_mulVec_c (s : A) (T C : Matrix (Fin R) (Fin R) A) (w : Fin (R + R) → A) (i : Fin R) :
    (senBlockIdempotent s T C).mulVec w (Fin.castAdd R i) =
      T.mulVec (fun k => w (Fin.castAdd R k)) i + s * w (Fin.natAdd R i) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, senBlockIdempotent_castAdd_castAdd, senBlockIdempotent_castAdd_natAdd]
  rw [smul_one_mulVec]

theorem e_mulVec_n (s : A) (T C : Matrix (Fin R) (Fin R) A) (w : Fin (R + R) → A) (i : Fin R) :
    (senBlockIdempotent s T C).mulVec w (Fin.natAdd R i) =
      C.mulVec (fun k => w (Fin.castAdd R k)) i + (w (Fin.natAdd R i) - T.mulVec (fun k => w (Fin.natAdd R k)) i) := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, senBlockIdempotent_natAdd_castAdd, e_nn, Matrix.sub_apply, sub_mul,
    Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

theorem connection_castAdd_block (d : A → A) (T C C' : Matrix (Fin R) (Fin R) A) (w : Fin (R + R) → A) (i : Fin R) :
    (senConnectionMatrix d T C C').mulVec w (Fin.castAdd R i) =
      ((T.map d).mulVec (fun k => w (Fin.castAdd R k)) i - C.mulVec (fun k => w (Fin.castAdd R k)) i) +
        T.mulVec (fun k => w (Fin.natAdd R k)) i := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, senConnectionMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem one_sub_mul_eq_smul_of_idempotent (s : A) (T C : Matrix (Fin R) (Fin R) A) (h : senBlockIdempotent s T C * senBlockIdempotent s T C = senBlockIdempotent s T C) :
    (1 - T) * T = s • C := by
  ext i j
  have hij := congrFun (congrFun h (Fin.castAdd R i)) (Fin.castAdd R j)
  simp only [Matrix.mul_apply, Fin.sum_univ_add, senBlockIdempotent_castAdd_castAdd, senBlockIdempotent_castAdd_natAdd, senBlockIdempotent_natAdd_castAdd] at hij
  rw [smul_one_mulVec] at hij
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  linear_combination -hij

theorem derivation_sum_mul_eq (d : A → A) (hd0 : d 0 = 0) (hadd : ∀ a b, d (a + b) = d a + d b)
    (hmul : ∀ a b, d (a * b) = d a * b + a * d b) (f g : Fin R → A) :
    d (∑ k, f k * g k) = ∑ k, d (f k) * g k + ∑ k, f k * d (g k) := by
  classical
  rw [← Finset.sum_add_distrib]
  induction (Finset.univ : Finset (Fin R)) using Finset.induction_on with
  | empty => simp [hd0]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih, hmul]

theorem theta_eigenvector_of_connection_eigensection (d : A → A) (hd0 : d 0 = 0) (hadd : ∀ a b, d (a + b) = d a + d b)
    (hmul : ∀ a b, d (a * b) = d a * b + a * d b) (s : A) (hs : d s = 1) (T C C' : Matrix (Fin R) (Fin R) A)
    (w : Fin (R + R) → A) (y : A) (he : (senBlockIdempotent s T C).mulVec w = w) (hna : senBlockConnection d s T C C' w = y • w)
    (i : Fin R) :
    s * d (w (Fin.castAdd R i)) + T.mulVec (fun k => w (Fin.castAdd R k)) i = (1 + y * s) * w (Fin.castAdd R i) := by
  have hE1 := congrFun he (Fin.castAdd R i)
  rw [e_mulVec_c] at hE1
  have hE2 := congrFun he (Fin.natAdd R i)
  rw [e_mulVec_n] at hE2
  have hN1 := congrFun hna (Fin.castAdd R i)
  rw [senBlockConnection, Pi.add_apply, e_mulVec_c, connection_castAdd_block, Pi.smul_apply, smul_eq_mul] at hN1
  have hdE1 := congrArg d hE1
  rw [hadd, hmul, hs, one_mul] at hdE1
  simp only [Matrix.mulVec, dotProduct] at hdE1 hN1 hE2 hE1 ⊢
  rw [derivation_sum_mul_eq d hd0 hadd hmul] at hdE1
  simp only [Matrix.map_apply] at hN1
  linear_combination (-s) * hdE1 + s * hN1 + s * hE2 + hE1

end
end AbsoluteGrothendieck.W71.Ti

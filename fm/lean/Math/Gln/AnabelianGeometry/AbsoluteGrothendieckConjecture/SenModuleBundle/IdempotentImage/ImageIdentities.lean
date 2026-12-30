import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.IdempotentImage.Statement

namespace AbsoluteGrothendieck.SenModuleBundle.IdempotentImage

open AbsoluteGrothendieck.SenModuleBundle.Stmt Matrix

section Blocks

variable {A : Type*} [CommRing A] {R : ℕ}

theorem ext_firstHalfCoords_lastHalfCoords {v v' : Fin (R + R) → A} (h1 : firstHalfCoords v = firstHalfCoords v')
    (h2 : lastHalfCoords v = lastHalfCoords v') : v = v' := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact congrFun h1 j
  · exact congrFun h2 j

theorem firstHalfCoords_add (v v' : Fin (R + R) → A) : firstHalfCoords (v + v') = firstHalfCoords v + firstHalfCoords v' := rfl

theorem lastHalfCoords_add (v v' : Fin (R + R) → A) : lastHalfCoords (v + v') = lastHalfCoords v + lastHalfCoords v' := rfl

theorem firstHalfCoords_smul (c : A) (v : Fin (R + R) → A) : firstHalfCoords (c • v) = c • firstHalfCoords v := rfl

theorem lastHalfCoords_smul (c : A) (v : Fin (R + R) → A) : lastHalfCoords (c • v) = c • lastHalfCoords v := rfl

theorem firstHalfCoords_fromBlocks_mulVec (P Q M N : Matrix (Fin R) (Fin R) A) (v : Fin (R + R) → A) :
    firstHalfCoords ((Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P Q M N)) *ᵥ v) =
      P *ᵥ firstHalfCoords v + Q *ᵥ lastHalfCoords v := by
  funext i
  simp only [firstHalfCoords, lastHalfCoords, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.reindex_apply,
    Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Pi.add_apply]

theorem blk_bot (P Q M N : Matrix (Fin R) (Fin R) A) (v : Fin (R + R) → A) :
    lastHalfCoords ((Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P Q M N)) *ᵥ v) =
      M *ᵥ firstHalfCoords v + N *ᵥ lastHalfCoords v := by
  funext i
  simp only [firstHalfCoords, lastHalfCoords, Matrix.mulVec, dotProduct, Fin.sum_univ_add, Matrix.reindex_apply,
    Matrix.submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Pi.add_apply]

theorem reindex_finSumFinEquiv_mul (M N : Matrix (Fin R ⊕ Fin R) (Fin R ⊕ Fin R) A) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv M * Matrix.reindex finSumFinEquiv finSumFinEquiv N =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (M * N) := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem reindex_finSumFinEquiv_map {B : Type*} (f : A → B) (M : Matrix (Fin R ⊕ Fin R) (Fin R ⊕ Fin R) A) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv M).map f =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (M.map f) := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_map]

end Blocks

section Dom

variable {A : Type*} [CommRing A] [IsDomain A] {R : ℕ}

theorem vector_smul_left_cancel {s : A} (hs : s ≠ 0) {x y : Fin R → A} (h : s • x = s • y) : x = y :=
  smul_right_injective (Fin R → A) hs h

theorem matrix_smul_left_cancel₂ {s : A} (hs : s ≠ 0) {X Y : Matrix (Fin R) (Fin R) A} (h : s • X = s • Y) :
    X = Y := by
  ext i j
  have h1 := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at h1
  exact mul_left_cancel₀ hs h1

theorem mul_comm_of_senQuadraticRelation {s : A} {T C : Matrix (Fin R) (Fin R) A} (hs : s ≠ 0) (hI : senQuadraticRelation s T C) :
    T * C = C * T := by
  refine matrix_smul_left_cancel₂ hs ?_
  calc s • (T * C) = T * (s • C) := (Matrix.mul_smul T s C).symm
    _ = T * ((1 - T) * T) := by rw [← hI]
    _ = ((1 - T) * T) * T := by noncomm_ring
    _ = (s • C) * T := by rw [hI]
    _ = s • (C * T) := Matrix.smul_mul s C T

theorem senBlockIdempotent_mul_self {s : A} {T C : Matrix (Fin R) (Fin R) A} (hs : s ≠ 0) (hI : senQuadraticRelation s T C) :
    senBlockIdempotent s T C * senBlockIdempotent s T C = senBlockIdempotent s T C := by
  have hc := mul_comm_of_senQuadraticRelation hs hI
  unfold senBlockIdempotent
  rw [reindex_finSumFinEquiv_mul, Matrix.fromBlocks_multiply]
  congr 1
  rw [Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.smul_mul, Matrix.one_mul, ← hI]; noncomm_ring
  · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, ← smul_add]; noncomm_ring
  · rw [Matrix.sub_mul, Matrix.one_mul, hc]; abel
  · rw [Matrix.mul_smul, Matrix.mul_one, ← hI]; noncomm_ring

theorem senBlockIdempotent_mulVec_eq_self_iff (v : Fin (R + R) → A) {s : A} {T C : Matrix (Fin R) (Fin R) A} (hs : s ≠ 0)
    (hI : senQuadraticRelation s T C) :
    (senBlockIdempotent s T C) *ᵥ v = v ↔ s • lastHalfCoords v = (1 - T) *ᵥ firstHalfCoords v := by
  have ht := firstHalfCoords_fromBlocks_mulVec T (s • 1) C (1 - T) v
  have hb := blk_bot T (s • 1) C (1 - T) v
  rw [Matrix.smul_mulVec, Matrix.one_mulVec] at ht
  unfold senBlockIdempotent
  constructor
  · intro h
    rw [h] at ht
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [eq_sub_iff_add_eq, add_comm]
    exact ht.symm
  · intro h
    have key : s • (C *ᵥ firstHalfCoords v) = s • (T *ᵥ lastHalfCoords v) := by
      rw [← Matrix.smul_mulVec, ← hI, ← Matrix.mulVec_smul, h, Matrix.mulVec_mulVec]
      congr 1
      noncomm_ring
    have key2 := vector_smul_left_cancel hs key
    apply ext_firstHalfCoords_lastHalfCoords
    · rw [ht, h, Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    · rw [hb, key2, Matrix.sub_mulVec, Matrix.one_mulVec]
      abel

theorem mulVec_lastHalf_eq_mulVec_firstHalf (v : Fin (R + R) → A) {s : A} {T C : Matrix (Fin R) (Fin R) A} (hs : s ≠ 0)
    (hI : senQuadraticRelation s T C) (h : s • lastHalfCoords v = (1 - T) *ᵥ firstHalfCoords v) :
    T *ᵥ lastHalfCoords v = C *ᵥ firstHalfCoords v := by
  refine vector_smul_left_cancel hs ?_
  rw [← Matrix.mulVec_smul, h, ← Matrix.smul_mulVec, ← hI, Matrix.mulVec_mulVec]
  congr 1
  noncomm_ring

end Dom

end AbsoluteGrothendieck.SenModuleBundle.IdempotentImage

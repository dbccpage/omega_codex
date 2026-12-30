import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.PrincipalSeriesZetaIntegrals

open Matrix RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.GodementJacquet.BlockDiagonalMatrices₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {R : Type} [CommRing R] {i l : ℕ}

def rb (M : Matrix (Fin i ⊕ Fin l) (Fin i ⊕ Fin l) R) : Matrix (Fin (i + l)) (Fin (i + l)) R :=
  reindex finSumFinEquiv finSumFinEquiv M

theorem rb_map_mul (M N : Matrix (Fin i ⊕ Fin l) (Fin i ⊕ Fin l) R) : rb (M * N) = rb M * rb N := by
  simp [rb, submatrix_mul_equiv]

theorem reindexBlocks_one : rb (1 : Matrix (Fin i ⊕ Fin l) (Fin i ⊕ Fin l) R) = 1 := by
  simp [rb, submatrix_one_equiv]

theorem reindexBlocks_add (M N : Matrix (Fin i ⊕ Fin l) (Fin i ⊕ Fin l) R) : rb (M + N) = rb M + rb N := by
  ext; simp [rb]

def bE : Blk (i + l) i ≃ Fin i × Fin l where
  toFun p := (⟨p.1.1, p.2.1⟩, ⟨p.1.2 - i, by have := p.2.2; have := p.1.2.isLt; omega⟩)
  invFun q := ⟨(Fin.castAdd l q.1, Fin.natAdd i q.2), by simp⟩
  left_inv p := by
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> simp; have := p.2.2; omega
  right_inv q := by
    apply Prod.ext <;> apply Fin.ext <;> simp

def UnipotentBlockMatrix₂ (x : Blk (i + l) i → R) : Matrix (Fin i) (Fin l) R := fun p q => x (bE.symm (p, q))
def xb (X : Matrix (Fin i) (Fin l) R) : Blk (i + l) i → R := fun c => X (bE c).1 (bE c).2

theorem Xb_xb_cancel (X : Matrix (Fin i) (Fin l) R) : UnipotentBlockMatrix₂ (xb X) = X := by
  ext p q; simp [UnipotentBlockMatrix₂, xb]

theorem blk_eq (x : Blk (i + l) i → R) : blk x = rb (fromBlocks 0 (UnipotentBlockMatrix₂ x) 0 0) := by
  ext a b
  refine Fin.addCases (fun p => ?_) (fun p => ?_) a <;> refine Fin.addCases (fun q => ?_) (fun q => ?_) b <;>
    simp [blk, rb, UnipotentBlockMatrix₂, bE]

theorem uni_val (x : Blk (i + l) i → R) : (uni x).val = rb (fromBlocks 1 (UnipotentBlockMatrix₂ x) 0 1) := by
  show 1 + blk x = _
  rw [blk_eq, ← reindexBlocks_one, ← reindexBlocks_add, ← fromBlocks_one, fromBlocks_add]; simp

theorem blockDiag_val (a : GL (Fin i) R) (d : GL (Fin l) R) : (bl a d).val = rb (fromBlocks a.val 0 0 d.val) := rfl

theorem blockDiag_inv_eq_fromBlocks (a : GL (Fin i) R) (d : GL (Fin l) R) : (bl a d).inv = rb (fromBlocks a.inv 0 0 d.inv) := rfl

theorem blockUpper_eq_reindex_fromBlocks (a : Mx i R) (y : Fin i → Fin l → R) (d : Mx l R) : bm a y d = rb (fromBlocks (of a) (of y) 0 (of d)) := rfl

theorem f_mul : bl (1 : GL (Fin i) R) (1 : GL (Fin l) R) = 1 ∧ ∀ (a a' : GL (Fin i) R) (d d' : GL (Fin l) R),
    bl (a * a') (d * d') = bl a d * bl a' d' := by
  refine ⟨Units.ext ?_, fun a a' d d' => Units.ext ?_⟩
  · rw [blockDiag_val]; simp [fromBlocks_one, reindexBlocks_one]
  · simp only [Units.val_mul, blockDiag_val]; rw [← rb_map_mul, fromBlocks_multiply]; simp

theorem f_det (a : Mx i R) (y) (d : Mx l R) : (bm a y d).det = (of a).det * (of d).det := by
  rw [blockUpper_eq_reindex_fromBlocks, rb, det_reindex_self, det_fromBlocks_zero₂₁]

theorem tinv_bl_eq_bl_tinv (a : GL (Fin i) R) (d : GL (Fin l) R) : transposeInverse₃ (bl a d) = bl (transposeInverse₃ a) (transposeInverse₃ d) := by
  apply Units.ext
  show (bl a d).invᵀ = rb (fromBlocks a.invᵀ 0 0 d.invᵀ)
  rw [blockDiag_inv_eq_fromBlocks, rb, reindex_apply, transpose_submatrix, fromBlocks_transpose]; simp [rb]

theorem f_add (x x' : Blk (i + l) i → R) : RamanujanSelberg.uni (x + x') = RamanujanSelberg.uni x * RamanujanSelberg.uni x' := by
  apply Units.ext
  show 1 + blk (x + x') = (1 + blk x) * (1 + blk x')
  have : blk (x + x') = blk x + blk x' := by
    ext a b; simp only [blk, of_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp
  rw [this, add_mul, mul_add, mul_add, blk_mul]; simp; abel

end
end GeneralLinearForms.GodementJacquet.BlockDiagonalMatrices₂

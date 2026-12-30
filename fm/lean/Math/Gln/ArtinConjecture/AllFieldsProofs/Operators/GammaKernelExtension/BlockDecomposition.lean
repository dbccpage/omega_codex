import Gln.ArtinConjecture.AllFields.EveryField.Operators.MatrixCocycleDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section

namespace ArtinAllFieldsProofs.BlockIntegralLattice
open ArtinAllFields.EF.Op

variable {k L : Type} [Field k] [Field L] [Algebra k L] {a b : ℕ}

theorem blk_symm_apply (x : SquareMatrix₁₃ (a + b) L) (i j : Fin a ⊕ Fin b) :
    (blk : Matrix (Fin a ⊕ Fin b) (Fin a ⊕ Fin b) L ≃ₐ[L] SquareMatrix₁₃ (a + b) L).symm x i j = x (finSumFinEquiv i) (finSumFinEquiv j) := by
  simp [blk]

variable (k L a b) in
def dec : SquareMatrix₁₃ (a + b) L ≃ₗ[k] (SquareMatrix₁₃ a L × SquareMatrix₁₃ b L) × (Matrix (Fin a) (Fin b) L × Matrix (Fin b) (Fin a) L) where
  toFun x := (((blk.symm x).toBlocks₁₁, (blk.symm x).toBlocks₂₂), ((blk.symm x).toBlocks₁₂, (blk.symm x).toBlocks₂₁))
  invFun y := blk (Matrix.fromBlocks y.1.1 y.2.1 y.2.2 y.1.2)
  map_add' x y := by
    ext i j <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, blk_symm_apply]
  map_smul' c x := by
    ext i j <;> simp [Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, blk_symm_apply]
  left_inv x := by
    simp only [Matrix.fromBlocks_toBlocks, AlgEquiv.apply_symm_apply]
  right_inv y := by
    simp only [AlgEquiv.symm_apply_apply, Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂,
      Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]

theorem dec_tri (l : SquareMatrix₁₃ a L × SquareMatrix₁₃ b L) (w : Matrix (Fin a) (Fin b) L) : dec k L a b (tri l w) = (l, (w, 0)) := by
  simp only [dec, tri, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, AlgEquiv.symm_apply_apply,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂]

theorem dec_symm_zero (l : SquareMatrix₁₃ a L × SquareMatrix₁₃ b L) : (dec k L a b).symm (l, 0) = tri l 0 := rfl

end ArtinAllFieldsProofs.BlockIntegralLattice

import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.ZarhinTrick.QuadrupleAction

namespace PadicSections.G.BilinearActionGram

open Matrix PadicSections.G.MatrixActionLinear

variable {F : Type} [Field F] {n : Type} [Fintype n]

theorem bil_act (Ψ : Matrix n n F) (M : Matrix (Fin 4) (Fin 4) F) (u v : Fin 4 → n → F) :
    ∑ i, (matrixQuadrupleAction M u i) ⬝ᵥ Ψ.mulVec (v i) = ∑ a, u a ⬝ᵥ Ψ.mulVec (matrixQuadrupleAction M.transpose v a) := by
  simp only [matrixQuadrupleAction_apply, sum_dotProduct, smul_dotProduct, Matrix.mulVec_sum,
    Matrix.mulVec_smul, dotProduct_sum, dotProduct_smul, Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem g_act (g : Matrix n n F) (M : Matrix (Fin 4) (Fin 4) F) (x : Fin 4 → n → F) :
    (fun i => g.mulVec (matrixQuadrupleAction M x i)) = matrixQuadrupleAction M (fun i => g.mulVec (x i)) := by
  funext i
  simp only [matrixQuadrupleAction_apply, Matrix.mulVec_sum, Matrix.mulVec_smul]

theorem gram (Ψ g : Matrix n n F) (x y : n → F) :
    (g.mulVec x) ⬝ᵥ Ψ.mulVec (g.mulVec y) = x ⬝ᵥ (g.transpose * Ψ * g).mulVec y := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x g.transpose,
    Matrix.vecMul_transpose]

end PadicSections.G.BilinearActionGram

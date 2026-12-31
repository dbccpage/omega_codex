import Mathlib

namespace PadicSections.G.MatrixActionLinear

open Matrix

variable {F : Type} [Field F] {V : Type} [AddCommGroup V] [Module F V]

def matrixQuadrupleAction (M : Matrix (Fin 4) (Fin 4) F) : (Fin 4 → V) →ₗ[F] (Fin 4 → V) where
  toFun x i := ∑ a, M i a • x a
  map_add' x y := by
    funext i
    simp [Finset.sum_add_distrib, smul_add]
  map_smul' c x := by
    funext i
    simp [Finset.smul_sum, smul_comm c]

theorem matrixQuadrupleAction_apply (M : Matrix (Fin 4) (Fin 4) F) (x : Fin 4 → V) (i : Fin 4) :
    matrixQuadrupleAction M x i = ∑ a, M i a • x a := rfl

theorem matrixQuadrupleAction_mul (M N : Matrix (Fin 4) (Fin 4) F) (x : Fin 4 → V) :
    matrixQuadrupleAction M (matrixQuadrupleAction N x) = matrixQuadrupleAction (M * N) x := by
  funext i
  simp only [matrixQuadrupleAction_apply, Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem matrixQuadrupleAction_one (x : Fin 4 → V) : matrixQuadrupleAction (1 : Matrix (Fin 4) (Fin 4) F) x = x := by
  funext i
  simp [matrixQuadrupleAction_apply, Matrix.one_apply]

theorem matrixQuadrupleAction_neg (M : Matrix (Fin 4) (Fin 4) F) (x : Fin 4 → V) :
    matrixQuadrupleAction (-M) x = -matrixQuadrupleAction M x := by
  funext i
  simp [matrixQuadrupleAction_apply, Finset.sum_neg_distrib]

theorem matrixQuadrupleAction_neg_one (x : Fin 4 → V) : matrixQuadrupleAction (-1 : Matrix (Fin 4) (Fin 4) F) x = -x := by
  rw [matrixQuadrupleAction_neg, matrixQuadrupleAction_one]

theorem mul_tr (I : Matrix (Fin 4) (Fin 4) F) (hI : I.transpose * I = -1) :
    I * I.transpose = -1 := by
  have h : (-I.transpose) * I = 1 := by rw [Matrix.neg_mul, hI, neg_neg]
  have h2 : I * (-I.transpose) = 1 := mul_eq_one_comm.1 h
  rw [Matrix.mul_neg] at h2
  rw [← neg_neg (I * I.transpose), h2]

end PadicSections.G.MatrixActionLinear

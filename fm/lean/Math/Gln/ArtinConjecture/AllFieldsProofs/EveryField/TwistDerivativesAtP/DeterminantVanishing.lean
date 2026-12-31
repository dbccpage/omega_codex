import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.KuranishiAtP
open scoped Matrix

theorem det_scalar_sub_eq_zero {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) {a : R}
    (h : (M - 1).charpoly.IsRoot (a - 1)) : (Matrix.scalar ι a - M).det = 0 := by
  have e : (M - 1).charpoly.eval (a - 1) = (Matrix.scalar ι a - M).det := by
    rw [Matrix.eval_charpoly]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [Matrix.scalar, hij, sub_eq_add_neg]
  exact e ▸ h

theorem det_one_sub_eq_zero {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) {a b : R}
    (h : (M - 1).charpoly.IsRoot (a - 1)) (ab : a * b = 1) : (1 - b • M).det = 0 := by
  have : 1 - b • M = b • (Matrix.scalar ι a - M) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.scalar, mul_sub, mul_comm b a, ab]
    · simp [Matrix.scalar, hij]
  rw [this, Matrix.det_smul, det_scalar_sub_eq_zero M h, mul_zero]

theorem det_one_sub_transpose_eq_zero {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι R) {a : R}
    (h : (M - 1).charpoly.IsRoot (a - 1)) (NM : N * M = 1) : (1 - a • Nᵀ).det = 0 := by
  have t : 1 - a • Nᵀ = (1 - a • N)ᵀ := by simp [Matrix.transpose_sub, Matrix.transpose_smul]
  have f : 1 - a • N = -(N * (Matrix.scalar ι a - M)) := by
    rw [Matrix.mul_sub, NM, neg_sub]
    congr 1
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one]
  rw [t, Matrix.det_transpose, f, Matrix.det_neg, Matrix.det_mul, det_scalar_sub_eq_zero M h, mul_zero, mul_zero]

end ArtinAllFieldsProofs.KuranishiAtP

import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.CommutingMatrices

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open Matrix

theorem det_oneAddGenericMatrix_conj {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (P Q : Matrix ι ι F) (hPQ : P * Q = 1) (N N' : Fin m → Matrix ι ι F) (hN : ∀ i, N i = P * N' i * Q) :
    (oneAddGenericMatrix N).det = (oneAddGenericMatrix N').det := by
  set f := (MvPolynomial.C : F →+* MvPolynomial (Fin m) F).mapMatrix (m := ι)
  have h1 : oneAddGenericMatrix N = f P * oneAddGenericMatrix N' * f Q := by
    simp only [oneAddGenericMatrix, hN, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    · rw [← map_mul, hPQ, map_one]
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      show (P * N' i * Q).map MvPolynomial.C = f P * f (N' i) * f Q
      rw [← map_mul, ← map_mul]; rfl
  rw [h1, Matrix.det_mul, Matrix.det_mul, mul_comm (f P).det, mul_assoc, ← Matrix.det_mul, ← map_mul,
    hPQ, map_one, Matrix.det_one, mul_one]

theorem det_oneAddGenericMatrix_leftMulMatrix_eq {F K : Type} [Field F] [Field K] [Algebra F K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (b b' : Module.Basis ι F K) (e : Fin m → K) :
    (oneAddGenericMatrix (fun i => Algebra.leftMulMatrix b (e i))).det =
      (oneAddGenericMatrix (fun i => Algebra.leftMulMatrix b' (e i))).det := by
  refine det_oneAddGenericMatrix_conj (b.toMatrix b') (b'.toMatrix b) (Module.Basis.toMatrix_mul_toMatrix_flip b b') _ _ fun i => ?_
  rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
    basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections

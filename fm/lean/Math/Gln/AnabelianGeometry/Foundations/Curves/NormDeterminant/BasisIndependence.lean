import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.ConjugationInvariance

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open Matrix

theorem leftMulMatrix_reindex_basis {F K : Type} [Field F] [Field K] [Algebra F K] {ι ι' : Type} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (b : Module.Basis ι' F K) (eq : ι' ≃ ι) (x : K) :
    Algebra.leftMulMatrix (b.reindex eq) x = (Algebra.leftMulMatrix b x).reindex eq eq := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.reindex_apply, Matrix.submatrix_apply,
    Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.reindex_apply]
  simp

theorem det_oneAddGenericMatrix_basis_indep {F K : Type} [Field F] [Field K] [Algebra F K] {ι ι' : Type} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {m : ℕ} (b : Module.Basis ι F K) (b' : Module.Basis ι' F K) (e : Fin m → K) :
    (oneAddGenericMatrix (fun i => Algebra.leftMulMatrix b (e i))).det =
      (oneAddGenericMatrix (fun i => Algebra.leftMulMatrix b' (e i))).det := by
  set eq := b'.indexEquiv b
  rw [det_oneAddGenericMatrix_leftMulMatrix_eq b (b'.reindex eq) e]
  have : oneAddGenericMatrix (fun i => Algebra.leftMulMatrix (b'.reindex eq) (e i)) =
      (oneAddGenericMatrix (fun i => Algebra.leftMulMatrix b' (e i))).reindex eq eq := by
    ext i j
    simp only [leftMulMatrix_reindex_basis, oneAddGenericMatrix, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [this, Matrix.det_reindex_self]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections

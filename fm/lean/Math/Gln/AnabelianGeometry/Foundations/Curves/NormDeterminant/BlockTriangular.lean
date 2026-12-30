import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.CommutingMatrices

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open Matrix

theorem det_oneAddGenericMatrix_blockTriangular {Ω : Type} [Field Ω] {ι α : Type} [Fintype ι] [DecidableEq ι] [LinearOrder α] {m : ℕ}
    (blk : ι → α) (N : Fin m → Matrix ι ι Ω) (h : ∀ i, (N i).BlockTriangular blk) :
    (oneAddGenericMatrix N).det = ∏ a ∈ Finset.univ.image blk, (oneAddGenericMatrix (fun i => (N i).toSquareBlock blk a)).det := by
  have hT : (oneAddGenericMatrix N).BlockTriangular blk := by
    intro p q hpq
    have hne : p ≠ q := fun he => (lt_irrefl _) (he ▸ hpq)
    simp [oneAddGenericMatrix, Matrix.sum_apply, Matrix.one_apply_ne hne, h _ hpq]
  rw [hT.det]
  refine Finset.prod_congr rfl fun a _ => ?_
  congr 1
  ext p q
  simp [oneAddGenericMatrix, Matrix.toSquareBlock_def, Matrix.sum_apply, Matrix.one_apply, Subtype.ext_iff]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections

import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.BlockTriangular
import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.Reduction

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open Matrix

theorem residue_det_oneAddGenericMatrix_eq_prod_block {F : Type} [Field F] (A : ValuationSubring F) {ι β : Type} [Fintype ι] [DecidableEq ι]
    [LinearOrder β] {m : ℕ} (M : Fin m → Matrix ι ι F) (hM : ∀ i p q, M i p q ∈ A) (blk : ι → β)
    (hT : ∀ i, ((M i).map (residueOrZero₂ A)).BlockTriangular blk) (α : Fin m →₀ ℕ) :
    ∃ h : (oneAddGenericMatrix M).det.coeff α ∈ A, IsLocalRing.residue A ⟨_, h⟩ =
      (∏ a ∈ Finset.univ.image blk,
        (oneAddGenericMatrix (fun i => ((M i).map (residueOrZero₂ A)).toSquareBlock blk a)).det).coeff α := by
  obtain ⟨h, e⟩ := residue_det_oneAddGenericMatrix_coeff A M hM α
  exact ⟨h, by rw [e, det_oneAddGenericMatrix_blockTriangular blk _ hT]⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections

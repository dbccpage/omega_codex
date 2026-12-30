import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.Defs
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTower.ResidueFieldAlgebraic

noncomputable section

namespace PadicSections
namespace G

open B

private theorem algebraicClosureAlgebraic_cl {K M : Type} [Field K] [Field M] (φ : K →+* M)
    (h : letI := φ.toAlgebra; Algebra.IsAlgebraic K M) :
    letI := ((algebraMap M (AlgebraicClosure M)).comp φ).toAlgebra
    Algebra.IsAlgebraic K (AlgebraicClosure M) := by
  letI i1 : Algebra K M := φ.toAlgebra
  have h2 : Algebra.IsAlgebraic K (AlgebraicClosure M) := by
    haveI : Algebra.IsAlgebraic K M := h
    exact Algebra.IsAlgebraic.trans K M (AlgebraicClosure M)
  have e : ((algebraMap M (AlgebraicClosure M)).comp φ).toAlgebra =
      (inferInstance : Algebra K (AlgebraicClosure M)) :=
    Algebra.algebra_ext _ _ (fun x => (IsScalarTower.algebraMap_apply K M (AlgebraicClosure M) x).symm)
  rw [e]
  exact h2

theorem residueClosure_isAlgebraic : ResidueClosureAlgebraic := by
  intro _ _ p l n g _ _ _ k₁ L A _ _ _ _ _ _ _ _ S _ _ O _ _ W hW _
  have hT : Algebra.IsAlgebraic L (twT k₁ L A l (Set.range S)) := by
    unfold twT
    exact IntermediateField.isAlgebraic_iSup (fun E => by
      haveI := E.2.1
      infer_instance)
  exact algebraicClosureAlgebraic_cl (grdOneLM W) (residueField_isAlgebraic_of_isAlgebraic (K := L) W)

end G
end PadicSections

import Gln.GaussianModel.Cohomology.Complexes.SheafComparison.Strictification
import Gln.GaussianModel.Cohomology.Complexes.StandardConditions.Main

namespace GaussianCohomology.Cx
open CategoryTheory RamanujanBound RamanujanBound.Variety Cut

theorem exists_norm_cl_le {k : Type} [Field k] (X : Variety k) [X.Projective] :
    ∃ C ≥ (0 : ℝ), ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R] (E : Cx X R), ‖E.cl‖ ≤ C * (esize E).toReal := by
  obtain ⟨N, C, p, h⟩ := exists_reduction X
  obtain ⟨c, q, b⟩ := exists_norm_cl_le_of_degrees X 0 (2 * N + X.width + 1)
  refine ⟨C * c, by positivity, fun R _ _ _ _ E => ?_⟩
  by_cases f : isFin _ E
  · refine h (fun E => ‖E.obj.cl‖) c q (fun A E B t => ?_) (fun E j z => ?_) ⟨E, f⟩
    · rw [(FinPart.isExt_iff.1 t).cl A.2 B.2]; exact norm_add_le ..
    · simpa [cl_shift, norm_smul, esize_shift, FinPart.norm_def] using b R (E.obj⟦j + N + X.width + 1⟧) (isFin_shift.2 E.2) fun _ _ i m =>
        (cohomologyLength_shift ..).trans ((polar X).cohomologyLength_eq_zero_of_exactAt (fun l _ _ => z l (by grind)) _)
  · rw [cl_of_not f, norm_zero]; positivity

end GaussianCohomology.Cx

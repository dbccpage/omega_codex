import Mathlib
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.RelationStatements

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem bruhat_holds : Bruhat := by
  intro K _ ga hdet hc
  refine ⟨!![1, ga 0 0 / ga 1 0; 0, 1], !![ga 1 0, ga 1 1; 0, ga 0 1 - ga 0 0 * ga 1 1 / ga 1 0],
    ?_, ?_, ?_, ?_, ?_⟩
  · simp [Matrix.det_fin_two_of]
  · simp
  · rw [Matrix.det_fin_two_of]
    rw [Matrix.det_fin_two] at hdet
    intro h
    apply hdet
    field_simp at h
    linear_combination -h
  · simp
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [swapMatrix₅, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

end FunctionFieldLFunctionRoots
end G
end PadicSections

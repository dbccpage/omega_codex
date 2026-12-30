import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] (l : ℕ) (D : Datum K)

theorem exists_level_forall_finset_mem (hO : OmAx l D) (m' : ℕ) (F : Finset D.Om) :
    ∃ M, m' ≤ M ∧ ∀ x ∈ F, x ∈ D.Omm M := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨m', le_rfl, by simp⟩
  | insert a F ha ih =>
    obtain ⟨M, hM, hF⟩ := ih
    obtain ⟨ma, hma⟩ := hO.2.2.1 a
    refine ⟨max M ma, le_trans hM (le_max_left _ _), ?_⟩
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hO.2.1 (le_max_right _ _) hma
    · exact hO.2.1 (le_max_left _ _) (hF x hx)

theorem exists_level_forall_coeff_mem (hO : OmAx l D) (m' : ℕ) (P Q : Polynomial D.Om) :
    ∃ M, m' ≤ M ∧ ∀ n, P.coeff n ∈ D.Omm M ∧ Q.coeff n ∈ D.Omm M := by
  classical
  obtain ⟨M, hM, hF⟩ := exists_level_forall_finset_mem l D hO m' (P.support.image P.coeff ∪ Q.support.image Q.coeff)
  refine ⟨M, hM, fun n => ⟨?_, ?_⟩⟩
  · by_cases hn : n ∈ P.support
    · exact hF _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn))
    · rw [Polynomial.notMem_support_iff.1 hn]; exact zero_mem _
  · by_cases hn : n ∈ Q.support
    · exact hF _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))
    · rw [Polynomial.notMem_support_iff.1 hn]; exact zero_mem _

end G
end PadicSections

end

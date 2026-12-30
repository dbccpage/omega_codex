import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.TransitionKernel
import Gln.AnabelianGeometry.Foundations.Algebra.PolynomialModel.Part01

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open Polynomial HE KummerReductionSourceData

theorem TgtAx2_holds : TgtAx2 := by
  intro p _ K _ X hX om _
  have hfin : ∀ κ, Finite ((TargetPolynomialModel X om).L κ) := fun κ => by
    have := finite_baseWittLevelRing X om hX.2.2.2.1 κ
    exact finite_degreeLT _
  have hC : ∀ κ, ∃ C : Submodule (BaseWittLevelRing X om κ) ((TargetPolynomialModel X om).A κ), IsCompl ((TargetPolynomialModel X om).L κ) C :=
    fun κ => (degreeLT_free_finite_isCompl _).2.2
  exact ⟨fun κ => degreeLT_free_finite_isCompl _, letter_operator_mem_lattice X hX om, exists_word_operator_mem_lattice_of_le_length X hX om, transition_smul X om,
    transition_letter_operator_comm X hX om,
    transition_on_stable_part (TargetPolynomialModel X om) hfin (letter_operator_mem_lattice X hX om) hC (polyModel_psi_mem_lattice X hX om) (polyModel_psi_lattice_surjective X hX om)
      (transition_smul X om) (transition_letter_operator_comm X hX om) (HzkTaMvD_key X hX om)⟩

end Hzk
end G
end PadicSections

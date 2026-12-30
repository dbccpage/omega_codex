import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CyclotomicStep.PowerSpan
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CyclotomicStep.ExactActionNorm
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

theorem T3a_of_G1 (hG1 : G1) : T3a := by
  intro l _ ν M γ z hν hνM hγ hc hz
  exact ⟨T3a_c1 hG1 ν M (by omega) hνM γ hγ hc.le z hz,
    T3a_c2 hG1 M (by omega) z hz,
    fun a ha j hj => T3a_c3 hG1 M (by omega) z hz a ha j hj,
    T3a_c4 hG1 ν M hν hνM γ hγ hc z hz⟩

end PadicSections.G.SectionDatumSenTheory

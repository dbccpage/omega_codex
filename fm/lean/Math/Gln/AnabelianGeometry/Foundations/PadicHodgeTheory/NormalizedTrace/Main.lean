import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.NormalizedTrace.Extension
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

theorem T3_of (hG0 : G0) (hG1 : G1) (hAx : AxLemma₄) : T3 := by
  intro l _ ν N γ hν hνN hγ hc
  exact ⟨normalizedTraceExtended N, T3_prj hG0 hG1 hAx ν N hν hνN γ hγ hc⟩

end PadicSections.G.SectionDatumSenTheory

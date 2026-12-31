import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverVanishing.InertiaInvariants
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverVanishing.LogarithmInjective
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

theorem C2_of (hN1 : N1) (hN2 : N2) (hN3 : N3) (hL2 : L2) (hL3 : L3) (hW2 : W2) (hAx : PadicSections.G.SectionDatumSenTheory.AxLemma₄) (hAxV : AxV) : C2 := by
  intro l f r _ k ρ R K _ _ P D C _ V x
  exact ⟨fun h => eq_zero_of_inertia_invariant hN1 hN2 hAx hAxV C V x h,
    fun ht hl => eq_zero_of_log_eq_zero hN1 hN2 hN3 hL2 hL3 hW2 C V x ht hl⟩

end PadicSections.G.LocalCurveModels

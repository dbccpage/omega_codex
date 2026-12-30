import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.FieldAsLocalization
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.RamifiedWittVectors.InvertingUniformizer
noncomputable section
open Classical
namespace PadicSections.G.RamifiedWittLocalization
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate PadicSections.G.LocalFieldIntegersDefinitions

set_option maxHeartbeats 1000000 in
theorem loc_of : Loc := by
  intro l _ B _ O sh k ϖ q hU A _ a0 pr te θ w hw hS
  have hw0 : ((w : k.1) : ℂ_[l]) ≠ 0 := by
    rw [hw]; intro h; exact hU.1 (Subtype.ext h)
  have hw1 : ‖((w : k.1) : ℂ_[l])‖ < 1 := by rw [hw]; exact hU.2.1
  have := PadicSections.G.FieldAsLocalization.isLocalization_away_of_norm_lt_one k w hw0 hw1
  subst hw
  obtain ⟨R, iR, al, A', pr', te', θ', ⟨g1, g2⟩, g3, ⟨g4, g5, g6⟩, g7⟩ :=
    PadicSections.G.InvertingUniformizer.exists_ring_inverting_uniformizer (LocalFieldIntegerSubring k) w a0 (algebraMap k.1 ℂ_[l]) pr te θ hw0 (fun c h => h) hS.cst
      (fun b => (hS.str b).1) hS.nrm hS.ker hS.nzd hS.sep hS.uniformizerComplete hS.lft
  refine ⟨R, iR, al, A', pr', te', θ', ⟨⟨g1, g2⟩, g3, ⟨fun b => ⟨(g4 b).1, (g4 b).2.trans (hS.str b).2⟩, g5, g6⟩, g7⟩⟩
end PadicSections.G.RamifiedWittLocalization

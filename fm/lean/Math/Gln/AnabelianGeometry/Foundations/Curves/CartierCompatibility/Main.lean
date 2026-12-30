import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.FormsStatement
import Gln.AnabelianGeometry.Foundations.Curves.CartierCompatibility.AdelesStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem cartierCompatibility_of_forms_of_adeles (ha : FormMapCommutesWithCartier) (hb : CartierCompatibilityAdeles) : SrE := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP X A B hX hA hB
  exact ⟨ha p K k Ω hp hU C hC Δ C' hC' Δ' P hP X A hX hA,
    hb p K k Ω hp hU C hC Δ C' hC' Δ' P hP X B hX hB⟩

end PadicSections.G.Mv

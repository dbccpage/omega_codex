import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.FormsStatement
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceAdditivity.AdelesStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem correspondenceAdditivity_of_formMap_of_pairingAdjoint (ha : FormMapAdditive) (hb : PairingAdjointAdditive) : SrD := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP X X' A A' B B' hX hX' hA hB hA' hB'
  obtain ⟨a1, a2⟩ := ha p K k Ω hp hU C hC Δ C' hC' Δ' P hP X X' A A' hX hX' hA hA'
  obtain ⟨b1, b2⟩ := hb p K k Ω hp hU C hC Δ C' hC' Δ' P hP X X' B B' hX hX' hB hB'
  exact ⟨a1, b1, fun h => ⟨a2 h, b2 h⟩⟩

end PadicSections.G.Mv

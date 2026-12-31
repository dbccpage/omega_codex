import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.PairingIndependence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem adeleCorrespondence_of_linearPairingAdjoint (h2 : ExistsLinearPairingAdjoint) (h1 : PairingIndependentOfChoice) (h3 : RationalPairingsSeparateForms) : SrB := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP X hX
  obtain ⟨B, hB⟩ := h2 p K k Ω hp hU C hC Δ C' hC' Δ' P hP X hX
  refine ⟨B, ?_, ?_⟩
  · intro ξ ζ hξ hζ η
    obtain ⟨ζ₀, hζ₀, he⟩ := hB ξ hξ
    rw [h1 p K k Ω hp hU C hC Δ C' hC' Δ' P hP X ξ ζ ζ₀ hX hξ hζ hζ₀ η]
    exact he η
  · intro B' hB'
    refine LinearMap.ext fun η => Subtype.ext ?_
    have hm : ((B' η : Δ.FormsWithBoundedPoles 0) : C.F) - ((B η : Δ.FormsWithBoundedPoles 0) : C.F) ∈ Δ.FormsWithBoundedPoles 0 :=
      Submodule.sub_mem _ (B' η).2 (B η).2
    have h0 := h3 p K k Ω hp hU C hC Δ _ hm (fun ξ hξ => by
      obtain ⟨ζ₀, hζ₀, he⟩ := hB ξ hξ
      rw [adelePairing_sub_right hp hU hC Δ, ← hB' ξ ζ₀ hξ hζ₀ η, he η, sub_self])
    exact sub_eq_zero.1 h0

end PadicSections.G.Mv

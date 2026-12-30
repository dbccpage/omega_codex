import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem residuePairingSpecialization_of_admissiblePairings (h1 : AdmissiblePairingsDifferIntegrally) (h2 : ExistsMatchedAdele) : SrP := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP X ξ hX hξ
  obtain ⟨ζ, hz1, hz2, hz3⟩ := h2 p K k Ω hp hU C hC Δ C' hC' P hP X ξ hX hξ
  refine ⟨ζ, hz1, hz2, ?_⟩
  intro s u rd rp u' rd' rp' hs hR hR' f Df Y' hf hDf hsupp
  obtain ⟨f₀, D₀, Y₀, hf₀, hD₀, hs₀, hw⟩ := hz3 s u rd rp u' rd' rp' hs hR hR'
  have h := h1 p K k Ω hp hU C hC Δ C' hC' P hP X ξ hX hξ s u rd rp hs hR f f₀ Df D₀ Y' Y₀
    hf hf₀ hDf hD₀ hsupp hs₀
  have := add_mem h hw
  simpa [sub_add_sub_cancel] using this

end PadicSections.G.Mv

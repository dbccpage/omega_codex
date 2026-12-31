import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.HigherPlacesLemmas

noncomputable section

namespace PadicSections
namespace G

open B

theorem layerPlacesOverPlaces_holds : LayerPlacesOverPlaces := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al be hH H S hSH bH hW bS hWS
    τ τ' hτ hτ' V V₁
  letI := layerInclusionAlgebra hSH; letI := layerConstantsAlgebra hSH
  letI := layerInclusionAlgebra (partnerSubgroup_mono al hSH); letI := layerConstantsAlgebra (partnerSubgroup_mono al hSH)
  have hA1 : Algebra.IsAlgebraic L A := hH.2.2.2.1.2.2.2.2.1
  obtain ⟨W, hWo⟩ := layerPlaceBijection_surj hA1 S (τ V₁)
  obtain ⟨V0, h01, h02⟩ := hWS W
  have e0 : V0 = τ V₁ := Subtype.ext (h01.symm.trans hWo)
  rw [e0] at h02
  obtain ⟨V2, h21, h22⟩ := hW W
  have hτs : ∀ X, (τ'.symm X).1 = X.1 := fun X => by
    rw [← hτ' (τ'.symm X), Equiv.apply_symm_apply]
  have key1 : ∀ f : fixedLayer H, algebraMap (fixedLayer H) (fixedLayer S) f ∈ V₁.1 ↔ f ∈ V2.1 := by
    intro f
    rw [← hτ V₁, ← hWo, ← h21]
    exact Iff.rfl
  have key2 : ∀ f : fixedLayer (partnerSubgroup₂ al H),
      algebraMap (fixedLayer (partnerSubgroup₂ al H)) (fixedLayer (partnerSubgroup₂ al S)) f ∈ (τ'.symm (bS (τ V₁))).1 ↔
        f ∈ (bH V2).1 := by
    intro f
    rw [hτs, ← h02, ← h22]
    exact Iff.rfl
  have A1 : PlaceLiesOver₂ V₁ V ↔ V = V2 := by
    unfold PlaceLiesOver₂
    simp only [key1]
    constructor
    · intro h
      exact Subtype.ext (ValuationSubring.ext _ _ h)
    · rintro rfl f
      exact Iff.rfl
  have A2 : PlaceLiesOver₂ (τ'.symm (bS (τ V₁))) (bH V) ↔ bH V = bH V2 := by
    unfold PlaceLiesOver₂
    simp only [key2]
    constructor
    · intro h
      exact Subtype.ext (ValuationSubring.ext _ _ h)
    · intro e f
      rw [e]
  rw [A1, A2, bH.apply_eq_iff_eq]

theorem upperLayerPlaceBijection_holds : UpperLayerPlaceBijection :=
  upperLayerPlaces_of_constants_change placesConstantsChange_holds principalDivisorConstantsChange_holds layerConstantsSameRange_holds layerPlacesOverPlaces_holds

end G
end PadicSections

end

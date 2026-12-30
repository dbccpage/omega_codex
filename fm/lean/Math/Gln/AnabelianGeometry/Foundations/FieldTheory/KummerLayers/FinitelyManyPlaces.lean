import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.FunctionFieldStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.PlacesBelow

noncomputable section

namespace PadicSections
namespace G

open B

theorem layer_finite_places_over : LayerPlacesOverCuspsFinite := by
  intro k L A _ _ _ _ _ l S hT H hH
  letI := layerConstantAlgebra H
  have hfun : IsFunField k (towerLayerField H) := isFunField_openLayer hT.1 hT.2.2.1 H hH
  haveI : IsAlgClosed k := hT.1
  have hS : S.Finite := hT.2.2.2.2.2.2.2.1
  have key : ∀ V₀ ∈ S, {V : HPlace k (towerLayerField H) |
      V.1.comap (algebraMap L (towerLayerField H)) = V₀.1}.Finite := by
    intro V₀ _
    have hne : ∃ y : L, y ∉ V₀.1 := by
      by_contra h
      push_neg at h
      exact V₀.2.2 (eq_top_iff.2 fun y _ => h y)
    obtain ⟨y, hy⟩ := hne
    have hy0 : y ≠ 0 := fun h => hy (h ▸ V₀.1.zero_mem)
    have hz0 : algebraMap L (towerLayerField H) y⁻¹ ≠ 0 := by
      rw [map_inv₀]
      exact inv_ne_zero ((map_ne_zero_iff _ (algebraMap L (towerLayerField H)).injective).2 hy0)
    refine (OOpMvB_fin_zero hfun hz0).subset fun V hV => ?_
    simp only [Set.mem_setOf_eq] at hV ⊢
    have h1 : (V.1.comap (algebraMap L (towerLayerField H))).valuation y⁻¹ < 1 := by
      rw [hV, OOpMvB_lt_aux, inv_inv]; exact Or.inr hy
    exact (OOpMvB_comap_lt V.1 (algebraMap L (towerLayerField H)) y⁻¹).1 h1
  have : layerPlaces₂ H = ⋃ V₀ ∈ S, {V : HPlace k (towerLayerField H) |
      V.1.comap (algebraMap L (towerLayerField H)) = V₀.1} := by
    ext V; simp [layerPlaces₂]
  rw [this]
  exact hS.biUnion key

end G
end PadicSections

end

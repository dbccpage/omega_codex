import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerRestriction.PlaceStabilizers

noncomputable section

namespace PadicSections
namespace G

open B

attribute [local instance] layerConstantAlgebra layerAmbientAlgebra
attribute [local instance high] layerTowerAlgebra

theorem inertia_layer_correspondence : inertiaLayerCorrespondence := by
  intro k L A _ _ _ _ _ l S _ H _ hL g
  constructor
  · rintro ⟨I, ⟨W, hW, rfl⟩, hg⟩
    exact ⟨placeToLayerTower H hL W, placeToLayerTower_over_layerPlaces H hL W hW, (layerTowerAction_mem_twStab_iff H hL g W).2 hg⟩
  · rintro ⟨W', hV, hs⟩
    refine ⟨twStab (placeFromLayerTower H hL W'), ⟨placeFromLayerTower H hL W', twOverSet_placeFromLayerTower H hL W' hV, rfl⟩, ?_⟩
    rw [← placeToLayerTower_placeFromLayerTower H hL W'] at hs
    exact (layerTowerAction_mem_twStab_iff H hL g _).1 hs

end G
end PadicSections

end

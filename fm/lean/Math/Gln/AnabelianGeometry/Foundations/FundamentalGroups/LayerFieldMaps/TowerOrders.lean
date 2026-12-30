import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.TowerCompatibility
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B

theorem layerElementHasOrder_of (hS : LayerConstantsFunField) : LayerElementHasOrder := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs H hH W hV f hf
  obtain ⟨-, -, hA, hF⟩ := hS p l k L A hp hl hlp hs H hH
  have := hA
  obtain ⟨-, hU, hD, -⟩ := PadicSections.V.CBaseT_base (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) hF
  have hk : ∀ c : fullTowerLayerConstants (fixedLayer H), algebraMap (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) c ∈
      W.1.comap (fixedLayer H).val.toRingHom := by
    rintro ⟨c, c0, rfl⟩
    exact W.2.2 c0
  let V : HPlace (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) := ⟨W.1.comap (fixedLayer H).val.toRingHom, hk, hV⟩
  obtain ⟨t, ht⟩ := hU V
  obtain ⟨D, hDf⟩ := hD f hf
  exact ⟨D V, t, ht.1, ht.2, hDf V t ht⟩

theorem layerMapsTowerCompatible_of_side (hS : LayerConstantsFunField) : LayerMapsTowerCompatible :=
  layerMapsTowerCompatible_of (layerElementHasOrder_of hS)

end G
end PadicSections

end

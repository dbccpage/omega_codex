import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerUnit.LocalDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.WildCovers.FunctionFields.DiscretePlaces

noncomputable section

namespace PadicSections
namespace G

open B

theorem layerFunctionHasOrder_holds : LayerFunctionHasOrder := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs H hH V t f ht hf
  obtain ⟨hk, hch, hL, -, -, -⟩ := hs
  have : IsAlgClosed (fullTowerLayerConstants (fixedLayer H)) := layerConstantsAlgClosed_holds k L A l hk _
  have : CharP (fullTowerLayerConstants (fixedLayer H)) p :=
    charP_of_injective_ringHom
      (RingHom.injective ((algebraMap L (fixedLayer H)).comp (algebraMap k L)).rangeRestrictField) p
  have hff : IsFunField (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) :=
    layerFunFieldOverImage_holds k L A l hk hL _ (layersAreFunFields_fin H hH)
  obtain ⟨t₀, ht₀, hv⟩ := PadicSections.Y.placesDiscrete_holds₂ p (fullTowerLayerConstants (fixedLayer H)) (fixedLayer H) hp hff V
  obtain ⟨n, hn⟩ := hv f hf
  have htv : V.1.valuation t = V.1.valuation t₀ := le_antisymm (ht₀.2 _ ht.1) (ht.2 _ ht₀.1)
  exact ⟨n, by rw [hn, htv]⟩

end G
end PadicSections

end

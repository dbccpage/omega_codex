import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.TripleMatching

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O

theorem layerPicTorsionCard_of (hF : LayersAreFunFieldsPrimeNeZero) : LayerPicTorsionCard := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs S hS
  obtain ⟨hac, hff, -⟩ := hF p l k L A hp hl hlp hs S hS
  have := hac
  obtain ⟨g, hg⟩ := (PadicSections.V.CBaseT_base (fullTowerLayerConstants (fixedLayer S)) (fixedLayer S) hff).1
  refine ⟨g, ?_⟩
  have h := (hs.2.2.2.2.2 S hS).2 g hg
  simpa using h

end G
end PadicSections

end

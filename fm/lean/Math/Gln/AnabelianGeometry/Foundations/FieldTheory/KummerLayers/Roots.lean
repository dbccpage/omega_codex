import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.RootsInTower
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.Statements

noncomputable section

namespace PadicSections
namespace G

open B

theorem kummerRootsInTower_of_layer (hLay : LayerTowerEqTower) : LayerKummerRootsInTower := by
  intro k L A _ _ _ _ _ l S hB H hH c
  letI := layerConstantAlgebra H
  letI := layerAmbientAlgebra H
  intro f hf
  obtain ⟨hk, hLf, hAc, hAlg, hl, hlk⟩ := hB
  obtain ⟨y0, hmem, hy0⟩ := exists_root_mem_tower_of_mem_kummerUnits (A := A) hk hAc (isFunField_openLayer hk hLf H hH) (layerPlaces₂ H)
    hl hlk c f hf
  have hT := (hLay k L A l S ⟨hk, hLf, hAc, hAlg, hl, hlk⟩ H hH y0).mp hmem
  refine ⟨⟨y0, hT⟩, Subtype.ext ?_⟩
  rw [SubmonoidClass.coe_pow]
  exact hy0

end G
end PadicSections

end

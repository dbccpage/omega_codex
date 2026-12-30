import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.RadicalExtensionKey
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.LayerGeneratedKey
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerLayers.LayerFunctionField

noncomputable section

namespace PadicSections
namespace G

open B

theorem key_kerCharLayer_isCyclicCover : KummerKernelLayerCyclicCover := by
  intro k L A _ _ _ _ _ l S hT z hz H hH
  letI := layerConstantAlgebra H
  intro f0 D0 hf0 hfD hnp ch0 hrel H₁ h1 hker
  letI := layerConstantAlgebra H₁
  letI := fixedLayerInclusionAlgebra h1
  haveI := isScalarTower_fixedLayer_inclusion h1
  haveI : IsAlgClosed k := hT.1
  obtain ⟨y, hy⟩ := exists_root_in_tower hT z hz H hH f0 D0 hf0 hfD
  have hadj := key_kerCharLayer_adjoin_root_eq_top hT.2.2.2.2.2.1 z hz H hH f0 hf0 ch0 hrel H₁ h1 hker y hy
  refine key_isFunField_cyclicCover_of_adjoin_root k (towerLayerField H) (towerLayerField H₁) (isFunField_openLayer hT.1 hT.2.2.1 H hH) l hT.2.2.2.2.2.1
    hT.2.2.2.2.2.2.1 f0 D0 hfD hnp _ ?_ hadj
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact hy

end G
end PadicSections

end

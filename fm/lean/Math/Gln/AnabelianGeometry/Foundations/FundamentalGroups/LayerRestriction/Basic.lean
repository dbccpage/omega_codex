import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.RestrictionStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.TowerMonotone

noncomputable section

namespace PadicSections
namespace G

open B

section LayerBaseFacts

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem fixedLayer_towK (H : Subgroup (towerGaloisGroup₂ k L A l S)) :
    letI := layerConstantAlgebra H
    IsScalarTower k L (towerLayerField H) := by
  letI := layerConstantAlgebra H
  exact IsScalarTower.of_algebraMap_eq' rfl

theorem fixedLayer_towA (H : Subgroup (towerGaloisGroup₂ k L A l S)) :
    letI := layerAmbientAlgebra H
    IsScalarTower L (towerLayerField H) A := by
  letI := layerAmbientAlgebra H
  exact IsScalarTower.of_algebraMap_eq fun x => rfl

theorem twBase_towerLayerField (hB : twBase k L A l) (H : Subgroup (towerGaloisGroup₂ k L A l S))
    (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S))) :
    letI := layerConstantAlgebra H
    letI := layerAmbientAlgebra H
    twBase k (towerLayerField H) A l := by
  letI := layerConstantAlgebra H
  letI := layerAmbientAlgebra H
  haveI : IsScalarTower k L (towerLayerField H) := fixedLayer_towK H
  haveI : IsScalarTower L (towerLayerField H) A := fixedLayer_towA H
  have : IsAlgClosed k := hB.1
  have := towerLayerField_finiteDimensional H hH
  have : Algebra.IsAlgebraic L A := hB.2.2.2.1
  refine ⟨hB.1, isFunField_of_finiteDimensional₅ (F := L) hB.2.1, hB.2.2.1, ?_, hB.2.2.2.2.1, hB.2.2.2.2.2⟩
  have hT : IsScalarTower L (towerLayerField H) A := inferInstance
  exact @Algebra.IsAlgebraic.tower_top L (towerLayerField H) A _ _ _ _ _ _ hT this

end LayerBaseFacts

end G
end PadicSections

end

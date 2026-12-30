import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.KummerCovers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LayerFieldMaps.LayerConstants

noncomputable section

namespace PadicSections
namespace G

open B

def FiniteExtIsFunField : Prop :=
  ∀ (K F E : Type) [Field K] [Field F] [Field E] [Algebra K F] [Algebra F E] [Algebra K E]
    [IsScalarTower K F E], IsAlgClosed K → IsFunField K F → FiniteDimensional F E →
      IsFunField K E

theorem upperLayerFunField_of (hS : LayerConstantsFunField) (hT : FiniteExtIsFunField) : UpperLayerFunField := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs H S hO hSO hSH
  obtain ⟨-, -, a1, f1⟩ := hS p l k L A hp hl hlp hs H hO
  let i1 := layerInclusionAlgebra hSH
  let i2 := layerConstantsAlgebra hSH
  have i3 := isScalarTower_layerConstants hSH
  have hfL : FiniteDimensional L (fixedLayer S) := finiteDimensional_towerLayerField_of_isOpen S hSO
  have htw : @IsScalarTower L (fixedLayer H) (fixedLayer S) _ i1.toSMul _ :=
    @IsScalarTower.of_algebraMap_eq L (fixedLayer H) (fixedLayer S) _ _ _ _ i1 _ (fun _ => rfl)
  have hfd : @Module.Finite (fixedLayer H) (fixedLayer S) _ _ i1.toModule :=
    @Module.Finite.of_restrictScalars_finite L (fixedLayer H) (fixedLayer S) _ _ _ _ i1.toModule _ htw hfL
  exact @hT _ _ _ _ _ _ _ i1 i2 i3 a1 f1 hfd

end G
end PadicSections

end

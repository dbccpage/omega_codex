import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.ClassDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B

theorem openSubgroupLayerHasGenus_holds : OpenSubgroupLayerHasGenus := by
  intro k L A _ _ _ _ _ l n g hk hl hlk S hC X hX
  haveI := hk
  haveI : FiniteDimensional L (IntermediateField.fixedField X) := towerLayerField_finiteDimensional X hX
  letI : Algebra k (IntermediateField.fixedField X) :=
    (grdOneIota (k₁ := k) (IntermediateField.fixedField X)).toAlgebra
  haveI : IsScalarTower k L (IntermediateField.fixedField X) := IsScalarTower.of_algebraMap_eq' rfl
  have hF : IsFunField k (IntermediateField.fixedField X) := isFunField_of_finiteDimensional₅ (F := L) hC.1
  obtain ⟨⟨g0, hg0⟩, -⟩ := PadicSections.V.CBaseT_base k _ hF
  exact ⟨g0, hg0⟩

end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.EqualCountDefs
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open B

theorem fixedField_hasGenus : FixedFieldHasGenus := by
  intro K F E _ _ _ _ _ _ _ hF U
  letI : Algebra K (IntermediateField.fixedField U) :=
    ((algebraMap F (IntermediateField.fixedField U)).comp (algebraMap K F)).toAlgebra
  haveI : IsScalarTower K F (IntermediateField.fixedField U) := IsScalarTower.of_algebraMap_eq' rfl
  have hF' : IsFunField K (IntermediateField.fixedField U) := isFunField_of_finiteDimensional₅ (F := F) hF
  obtain ⟨⟨g0, hg0⟩, -⟩ := PadicSections.V.CBaseT_base K _ hF'
  exact ⟨g0, hg0⟩

end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.CountableModel
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExtension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LinearDisjointness
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochDimension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.TransitivityOnPlaces
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.InvariantDivisorClasses
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.IsomorphismExtension

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable (k1 KK F1 F : Type) [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem constantExtension_one_holds : C1 k1 KK F1 F := fun hM =>
  place_extension_of_linearDisjoint (k1 := k1) (KK := KK) (F1 := F1) (F := F)
    (fun ι b hb => linearIndependent_algebraMap_model hM ι b hb) hM

theorem constant_extension_statements : C0 ∧ C1 k1 KK F1 F ∧ C2 k1 KK F1 F ∧ C3 k1 KK F1 F ∧ C4 k1 KK F1 F ∧
    C6 k1 KK F1 F :=
  ⟨ConstantExtensionModelExists.c0, constantExtension_one_holds k1 KK F1 F, finrank_and_genus_eq_of_constant_extension, transitive_on_places_off_rational_points,
    invariantDivisorClasses_of_constantExtension (constantExtension_one_holds k1 KK F1 F) transitive_on_places_off_rational_points, modelIsomorphismExtends_holds k1 KK F1 F⟩

end UltralimitFunctionField
end G
end PadicSections

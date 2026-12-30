import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochSpan

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

theorem finrank_and_genus_eq_of_constant_extension : UltralimitFunctionField.C2 k1 KK F1 F := by
  intro hM e he
  refine ⟨fun D hD => ?_, isGenus_iff_of_isModel hM⟩
  have hEq : LSp (D.mapDomain e) = Submodule.span KK (algebraMap F1 F '' (LSp D : Set F1)) :=
    le_antisymm (riemannRochSpace_mapDomain_le_span hM e he D) (span_image_le_riemannRochSpace_mapDomain hM e he D)
  obtain ⟨h1, h2⟩ := finrank_span_image_riemannRochSpace hM D
  rw [hEq]
  exact ⟨h1, h2⟩

end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Statement
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Construction
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.FinitelyGenerated
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.ConstantField

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem constantExtension_exists_holds : ConstantExtensionsExist := by
  intro ka K _ _ _ _ m hK hm
  obtain ⟨ka', K', i1, i2, i3, i4, i5, hcard, hc, hcl, hfr, hfin, hdeg⟩ :=
    exists_constantExtension_finrank_eq ka K m hK.2.2 hm
  letI : Algebra ka K' := ((algebraMap K K').comp (algebraMap ka K)).toAlgebra
  haveI : IsScalarTower ka K K' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower ka ka' K' := IsScalarTower.of_algebraMap_eq (fun a => hc a)
  haveI : FiniteDimensional ka ka' := Module.finite_of_finrank_pos (by omega)
  haveI : Algebra.IsIntegral K K' := Algebra.IsIntegral.of_finite K K'
  obtain ⟨bl, hbl⟩ := exists_placeBelow_constantExtension ka K ka' K' hc
  obtain ⟨h1, h2⟩ := constantExtension_fg_and_transcendental hcl hK
  exact ⟨ka', K', i1, i2, i3, i4, i5, bl, hcard,
    ⟨h1, h2, constantExtension_algebraic_mem_range hK.2.2 (by rw [hfr, hdeg])⟩, hc, hcl, hbl⟩

end FunctionFieldLFunctionRoots₂
end G
end PadicSections

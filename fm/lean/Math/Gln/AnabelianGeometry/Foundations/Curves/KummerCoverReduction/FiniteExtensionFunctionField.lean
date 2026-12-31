import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverReduction.Statements

noncomputable section

universe u

namespace PadicSections
namespace G
namespace V

open PadicSections.V

theorem finiteExtIsFunctionField_holds : PadicSections.G.Z.FiniteExtIsFunctionField.{u} := by
  intro k K L _ _ _ _ _ _ _ hk hfin hK
  obtain ⟨hfg, ⟨x, hxt, hxa⟩, -⟩ := hK
  refine ⟨?_, ⟨algebraMap K L x, ?_, ?_⟩, ?_⟩
  · have h1 : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hfg
    have h2 : Algebra.EssFiniteType K L := inferInstance
    exact IntermediateField.fg_top_iff.mpr (Algebra.EssFiniteType.comp k K L)
  · exact (transcendental_algebraMap_iff (algebraMap K L).injective).mpr hxt
  · set f : K →ₐ[k] L := IsScalarTower.toAlgHom k K L
    set E : IntermediateField k K := IntermediateField.adjoin k {x}
    set E' : IntermediateField k L := IntermediateField.adjoin k {algebraMap K L x}
    have hEE : E.map f = E' := by
      simp only [E, E', IntermediateField.adjoin_map, Set.image_singleton]
      rfl
    let e : E ≃ₐ[k] E' := (IntermediateField.equivMap E f).trans (IntermediateField.equivOfEq hEE)
    let _ : Algebra E E' := e.toRingHom.toAlgebra
    have : IsScalarTower E E' L := IsScalarTower.of_algebraMap_eq fun z => rfl
    have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    have : Algebra.IsAlgebraic E K := hxa
    have : Algebra.IsAlgebraic E L := Algebra.IsAlgebraic.trans E K L
    exact Algebra.IsAlgebraic.extendScalars (R := E) e.injective
  · intro a ha
    have hdeg := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ha.isIntegral)
    exact minpoly.mem_range_of_degree_eq_one k a hdeg

end V
end G
end PadicSections

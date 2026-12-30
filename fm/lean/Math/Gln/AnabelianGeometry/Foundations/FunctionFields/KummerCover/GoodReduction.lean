import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.KummerCover.AlgebraicClosureStatements

noncomputable section

namespace PadicSections
namespace H

open PadicSections.B Polynomial

theorem isFunField_of_finiteDimensional₆ (E F F' : Type) [Field E] [IsAlgClosed E] [Field F] [Field F']
    [Algebra E F] [Algebra F F'] [Algebra E F'] [IsScalarTower E F F'] [FiniteDimensional F F']
    (hF : IsFunField E F) : IsFunField E F' := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hF.1
    rw [IntermediateField.fg_top_iff] at h1 ⊢
    exact Algebra.EssFiniteType.comp E F F'
  · obtain ⟨x, hx, halg⟩ := hF.2.1
    let φ := IsScalarTower.toAlgHom E F F'
    refine ⟨φ x, ?_, ?_⟩
    · exact hx.ringHom_of_comp_eq (RingHom.id E) (algebraMap F F')
        Function.surjective_id (algebraMap F F').injective
        (RingHom.ext fun z => by simp [IsScalarTower.algebraMap_apply E F F' z])
    · let K := IntermediateField.adjoin E ({x} : Set F)
      have hK : IntermediateField.adjoin E ({φ x} : Set F') = K.map φ := by
        rw [IntermediateField.adjoin_map, Set.image_singleton]
      rw [hK]
      have : Algebra.IsAlgebraic K F' := Algebra.IsAlgebraic.trans K F F'
      exact Algebra.IsAlgebraic.of_ringHom_of_comp_eq
        ((IntermediateField.equivMap K φ).symm : K.map φ →+* K) (RingHom.id F')
        (IntermediateField.equivMap K φ).symm.surjective Function.injective_id
        (by
          ext z
          change φ ((IntermediateField.equivMap K φ).symm z : F) = (z : F')
          have := congrArg Subtype.val ((IntermediateField.equivMap K φ).apply_symm_apply z)
          rw [← this]
          rfl)
  · intro a ha
    have h1 := IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible ha.isIntegral)
    exact minpoly.natDegree_eq_one_iff.1 (natDegree_eq_of_degree_eq_some h1)

end H
end PadicSections

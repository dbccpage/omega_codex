import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs

noncomputable section

namespace PadicSections
namespace G
namespace ElementDegreeFiniteExtension

open UltralimitFunctionField

theorem fdeg_algebraMap_eq_finrank_mul {K E M : Type} [Field K] [Field E] [Field M] [Algebra K E] [Algebra K M]
    [Algebra E M] [IsScalarTower K E M] (x : E) :
    functionDegree₂ K M (algebraMap E M x) = Module.finrank E M * functionDegree₂ K E x := by
  unfold functionDegree₂
  set φ := IsScalarTower.toAlgHom K E M
  set A0 := IntermediateField.adjoin K ({x} : Set E)
  have hA : A0.map φ = IntermediateField.adjoin K ({algebraMap E M x} : Set M) := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let e : A0 ≃ₐ[K] IntermediateField.adjoin K ({algebraMap E M x} : Set M) :=
    (IntermediateField.equivMap A0 φ).trans (IntermediateField.equivOfEq hA)
  haveI : IsScalarTower A0 E M := inferInstance
  have h1 : Module.finrank A0 M = Module.finrank A0 E * Module.finrank E M :=
    (Module.finrank_mul_finrank A0 E M).symm
  have h2 : Module.finrank A0 M =
      Module.finrank (IntermediateField.adjoin K ({algebraMap E M x} : Set M)) M :=
    Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl M) (by
      ext a
      rfl)
  rw [← h2, h1, mul_comm]

end ElementDegreeFiniteExtension
end G
end PadicSections

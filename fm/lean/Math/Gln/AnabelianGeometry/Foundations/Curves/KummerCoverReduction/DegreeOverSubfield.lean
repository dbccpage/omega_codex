import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverReduction.Statements

noncomputable section

universe u

namespace PadicSections
namespace G
namespace V

open PadicSections.V

theorem simpleSubfieldDegreeTower_holds : Z.SimpleSubfieldDegreeTower.{u} := by
  intro K F F' _ _ _ _ _ _ _ N x _ hFF' _
  let E := IntermediateField.adjoin K ({x} : Set F)
  let f : F →ₐ[K] F' := IsScalarTower.toAlgHom K F F'
  have hE' : IntermediateField.adjoin K ({algebraMap F F' x} : Set F') = E.map f := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [hE']
  have h1 : Module.finrank E F' = Module.finrank (E.map f) F' :=
    Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap E f).toRingEquiv
      (RingEquiv.refl F') (by ext a; rfl)
  rw [← h1, ← Module.finrank_mul_finrank E F F', hFF', mul_comm]

end V
end G
end PadicSections

import Mathlib

namespace PadicSections
namespace G

theorem finrank_adjoin_eq_mul_finrank {k F : Type} [Field k] [Field F] [Algebra k F] (E : IntermediateField k F)
    (x0 : E) :
    Module.finrank (IntermediateField.adjoin k ({(x0 : F)} : Set F)) F =
      Module.finrank (IntermediateField.adjoin k ({x0} : Set E)) E * Module.finrank E F := by
  set L1 := IntermediateField.adjoin k ({(x0 : F)} : Set F)
  set L0 := IntermediateField.adjoin k ({x0} : Set E)
  have hle : L1 ≤ E := IntermediateField.adjoin_le_iff.2 (by simp)
  letI : Algebra L1 E := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  haveI : IsScalarTower L1 E F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hmap : L0.map E.val = L1 := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let i : L0 ≃+* L1 :=
    ((IntermediateField.equivMap L0 E.val).trans (IntermediateField.equivOfEq hmap)).toRingEquiv
  have h1 : Module.finrank L0 E = Module.finrank L1 E :=
    Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl E) (by
      ext a
      rfl)
  rw [h1, Module.finrank_mul_finrank]

end G
end PadicSections

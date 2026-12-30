import Mathlib

noncomputable section

namespace PadicSections
namespace G

namespace VDegTow

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

def idx (z : F →ₐ[k] K₁) : ℕ :=
  letI : Algebra F K₁ := z.toRingHom.toAlgebra
  Module.finrank F K₁

theorem tower (z : F →ₐ[k] K₁) (f : F) :
    Module.finrank (IntermediateField.adjoin k {f}) F * idx z =
      Module.finrank (IntermediateField.adjoin k {z f}) K₁ := by
  letI : Algebra F K₁ := z.toRingHom.toAlgebra
  letI : Algebra (IntermediateField.adjoin k {f}) K₁ :=
    ((algebraMap F K₁).comp (algebraMap (IntermediateField.adjoin k {f}) F)).toAlgebra
  haveI : IsScalarTower (IntermediateField.adjoin k {f}) F K₁ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [idx, Module.finrank_mul_finrank]
  have hE : (IntermediateField.adjoin k {f}).map z = IntermediateField.adjoin k {z f} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
  let i : IntermediateField.adjoin k {f} ≃+* IntermediateField.adjoin k {z f} :=
    (((IntermediateField.adjoin k {f}).equivMap z).trans (IntermediateField.equivOfEq hE)).toRingEquiv
  exact Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl K₁) (by ext x; rfl)

theorem transc (z : F →ₐ[k] K₁) {f : F} (hf : Transcendental k f) : Transcendental k (z f) :=
  fun h => hf ((isAlgebraic_algHom_iff z z.toRingHom.injective).1 h)

end VDegTow

end G
end PadicSections

end

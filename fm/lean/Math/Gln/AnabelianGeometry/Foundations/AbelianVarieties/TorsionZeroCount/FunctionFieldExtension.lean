import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.TranscendenceDegree
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.FiniteExtension

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace FunctionFieldExtension

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem funField_up (hk : IsAlgClosed k) (E₁ M : IntermediateField k Ω) (h : E₁ ≤ M)
    (hE₁ : B.IsFunField k E₁) (hfin : FiniteDimensional E₁ (extendScalars h)) :
    B.IsFunField k M := by
  obtain ⟨-, ⟨t, ht, -⟩, -⟩ := id hE₁
  letI : Algebra E₁ M := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI hst : IsScalarTower k E₁ M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let eM : extendScalars h ≃ₗ[E₁] M :=
    { toFun := fun a => ⟨a.1, a.2⟩
      invFun := fun a => ⟨a.1, a.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI fdL : FiniteDimensional E₁ M := Module.Finite.equiv eM
  have hfd1 := (PadicSections.G.HR.of_transc hE₁ ht).2
  letI : Algebra (adjoin k {t}) M :=
    ((algebraMap E₁ M).comp (algebraMap (adjoin k {t}) E₁)).toAlgebra
  haveI : IsScalarTower (adjoin k {t}) E₁ M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI hfd0 : FiniteDimensional (adjoin k {t}) M := Module.Finite.trans E₁ M
  let f : E₁ →ₐ[k] M := IsScalarTower.toAlgHom k E₁ M
  have hmap : (adjoin k {t}).map f = adjoin k {algebraMap E₁ M t} := by
    rw [adjoin_map, Set.image_singleton]; rfl
  let e : adjoin k {t} ≃+* adjoin k {algebraMap E₁ M t} :=
    ((adjoin k {t}).equivMap f).toRingEquiv.trans (IntermediateField.equivOfEq hmap).toRingEquiv
  have he : (algebraMap (adjoin k {algebraMap E₁ M t}) M).comp (e : _ →+* _) =
      ((RingEquiv.refl M : M ≃+* M) : M →+* M).comp (algebraMap (adjoin k {t}) M) := by
    ext a
    rfl
  have fd' : FiniteDimensional (adjoin k {algebraMap E₁ M t}) M :=
    @Module.Finite.of_equiv_equiv _ _ _ _ _ _ _ _ _ _ e (RingEquiv.refl M) he hfd0
  exact FunctionFieldOfFiniteExtension.funField_of_finite hk hE₁ t ht fd'

end FunctionFieldExtension

end PadicSections.G.Mv

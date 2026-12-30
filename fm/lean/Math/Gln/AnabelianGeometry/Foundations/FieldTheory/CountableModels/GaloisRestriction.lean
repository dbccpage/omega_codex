import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ConstantExtensionRestriction

variable {F1 A1 F A : Type} [Field F1] [Field A1] [Algebra F1 A1] [Field F] [Field A]
  [Algebra F A] [Algebra F1 F] [Algebra F1 A] [IsScalarTower F1 F A]
  (j : A1 →ₐ[F1] A) (M1 : IntermediateField F1 A1) (M : IntermediateField F A)
  (hjM : ∀ y ∈ M1, j y ∈ M)

def iota : M1 →+* M where
  toFun y := ⟨j y, hjM y y.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

@[reducible] def alg : Algebra M1 M := (iota j M1 M hjM).toAlgebra

theorem tower : @IsScalarTower F1 M1 M _ (alg j M1 M hjM).toSMul _ := by
  let _ := alg j M1 M hjM
  refine IsScalarTower.of_algebraMap_eq (fun x => ?_)
  apply Subtype.ext
  change algebraMap F1 A x = j (algebraMap F1 A1 x)
  exact (j.commutes x).symm

def rh [Normal F1 M1] : (M ≃ₐ[F] M) →* (M1 ≃ₐ[F1] M1) :=
  letI := alg j M1 M hjM
  letI := tower j M1 M hjM
  { toFun := fun g => (g.restrictScalars F1).restrictNormal M1
    map_one' := by
      apply AlgEquiv.ext; intro y
      apply (algebraMap M1 M).injective
      rw [AlgEquiv.restrictNormal_commutes]; rfl
    map_mul' := fun g h => by
      apply AlgEquiv.ext; intro y
      apply (algebraMap M1 M).injective
      rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.mul_apply, AlgEquiv.restrictNormal_commutes,
        AlgEquiv.restrictNormal_commutes]
      rfl }

theorem galois_apply_eq_map_restriction_rh [Normal F1 M1] (g : M ≃ₐ[F] M) (y : M1) :
    ((g ⟨j y, hjM y y.2⟩ : M) : A) = j ((rh j M1 M hjM g y : M1) : A1) := by
  let _ := alg j M1 M hjM
  let _ := tower j M1 M hjM
  have h := AlgEquiv.restrictNormal_commutes (g.restrictScalars F1) M1 y
  exact (congrArg Subtype.val h).symm

end ConstantExtensionRestriction
end G
end PadicSections

import Mathlib
open scoped NumberField Pointwise
noncomputable section
namespace ArtinSoluble

abbrev Qb : Type := AlgebraicClosure ℚ
abbrev GQ : Type := Qb ≃ₐ[ℚ] Qb
abbrev AlgebraicIntegers₃ : Type := 𝓞 Qb

instance : IsAlgClosure ℚ Qb := AlgebraicClosure.instIsAlgClosure ℚ
instance : Algebra.IsAlgebraic ℚ Qb := IsAlgClosure.isAlgebraic
instance : IsGalois ℚ Qb := {}
instance : CompactSpace GQ := inferInstance
instance : T2Space GQ := inferInstance
instance : TotallyDisconnectedSpace GQ := inferInstance

@[ext] structure QPlace : Type where
  ideal : Ideal AlgebraicIntegers₃
  isMaximal : ideal.IsMaximal

namespace QPlace
attribute [instance] isMaximal

instance : MulAction GQ QPlace where
  smul g v := ⟨g • v.ideal, Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv GQ AlgebraicIntegers₃ g)⟩
  one_smul v := QPlace.ext (one_smul GQ v.ideal)
  mul_smul g h v := QPlace.ext (mul_smul g h v.ideal)

@[simp] theorem smul_ideal (g : GQ) (v : QPlace) : (g • v).ideal = g • v.ideal := rfl

def char (v : QPlace) : ℕ := ringChar (AlgebraicIntegers₃ ⧸ v.ideal)
def D (v : QPlace) : Subgroup GQ := MulAction.stabilizer GQ v
def I (v : QPlace) : Subgroup GQ := v.ideal.inertia GQ
def IsFrob (v : QPlace) (g : GQ) : Prop := ∀ x : AlgebraicIntegers₃, g⁻¹ • x - x ^ v.char ∈ v.ideal

end QPlace
end ArtinSoluble

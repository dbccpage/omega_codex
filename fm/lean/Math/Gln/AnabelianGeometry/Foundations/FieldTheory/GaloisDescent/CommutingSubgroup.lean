import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.FrobeniusPowerOnConstants
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.OpenNeighbourhoods
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.CommutingStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.FrobeniusLift
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.GeometricNormal

noncomputable section

namespace PadicSections
namespace G

def TransportCommutingSubgroup {G₁ G₂ M₁ M₂ : Type} [Group G₁] [Group G₂] [Field M₁] [Field M₂]
    [MulSemiringAction G₁ M₁] [MulSemiringAction G₂ M₂]
    (al : G₂ ≃* G₁) (th : M₂ ≃+* M₁) : Subgroup G₂ where
  carrier := {h | ∀ y, al h • th y = th (h • y)}
  mul_mem' := by
    intro a b ha hb y
    simp only [Set.mem_setOf_eq] at ha hb ⊢
    rw [map_mul, mul_smul, hb, ha, mul_smul]
  one_mem' := by
    intro y
    simp
  inv_mem' := by
    intro a ha y
    simp only [Set.mem_setOf_eq] at ha ⊢
    have h1 := ha (a⁻¹ • y)
    rw [smul_inv_smul] at h1
    rw [map_inv, ← h1, inv_smul_smul]

end G
end PadicSections

end

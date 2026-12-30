import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open MonoidAlgebra

variable {W G : Type} [CommRing W] [Group G] [Fintype G] {n : ℕ}

def MonoidAlgebraMulRight (a : MonoidAlgebra W G) : (Fin n → MonoidAlgebra W G) →ₗ[W] (Fin n → MonoidAlgebra W G) :=
  (LinearMap.mulRight W a).compLeft (Fin n)

theorem monoidAlgebraMulRight_apply (a : MonoidAlgebra W G) (v : Fin n → MonoidAlgebra W G) (c : Fin n) :
    MonoidAlgebraMulRight a v c = v c * a := rfl

theorem monoidAlgebraMulRight_monoidAlgebraMulRight (a b : MonoidAlgebra W G) (v : Fin n → MonoidAlgebra W G) :
    MonoidAlgebraMulRight a (MonoidAlgebraMulRight b v) = MonoidAlgebraMulRight (b * a) v := by
  funext c; simp [monoidAlgebraMulRight_apply, mul_assoc]

def GroupAverageMap (p : (Fin n → MonoidAlgebra W G) →ₗ[W] (Fin n → MonoidAlgebra W G)) :
    (Fin n → MonoidAlgebra W G) →ₗ[W] (Fin n → MonoidAlgebra W G) :=
  ∑ g : G, MonoidAlgebraMulRight (single g 1) ∘ₗ p ∘ₗ MonoidAlgebraMulRight (single g⁻¹ 1)

theorem groupAverageMap_single (p : (Fin n → MonoidAlgebra W G) →ₗ[W] (Fin n → MonoidAlgebra W G))
    (h : G) (v : Fin n → MonoidAlgebra W G) :
    GroupAverageMap p (MonoidAlgebraMulRight (single h 1) v) = MonoidAlgebraMulRight (single h 1) (GroupAverageMap p v) := by
  simp only [GroupAverageMap, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
  simp only [monoidAlgebraMulRight_monoidAlgebraMulRight, single_mul_single, one_mul]
  refine Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ (fun g => ?_)
  simp [mul_assoc, mul_inv_rev]

theorem groupAverageMap_rm (p : (Fin n → MonoidAlgebra W G) →ₗ[W] (Fin n → MonoidAlgebra W G))
    (a : MonoidAlgebra W G) (v : Fin n → MonoidAlgebra W G) :
    GroupAverageMap p (MonoidAlgebraMulRight a v) = MonoidAlgebraMulRight a (GroupAverageMap p v) := by
  induction a using MonoidAlgebra.induction_on with
  | of g => rw [MonoidAlgebra.of_apply]; exact groupAverageMap_single p g v
  | add a b ha hb =>
    have e1 : ∀ w : Fin n → MonoidAlgebra W G, MonoidAlgebraMulRight (a + b) w = MonoidAlgebraMulRight a w + MonoidAlgebraMulRight b w := by
      intro w; funext c; simp [monoidAlgebraMulRight_apply, mul_add]
    rw [e1, map_add, ha, hb, e1]
  | smul r a ha =>
    have e1 : ∀ w : Fin n → MonoidAlgebra W G, MonoidAlgebraMulRight (r • a) w = r • MonoidAlgebraMulRight a w := by
      intro w; funext c; simp [monoidAlgebraMulRight_apply, mul_smul_comm]
    rw [e1, map_smul, ha, e1]

end Hzk
end G
end PadicSections

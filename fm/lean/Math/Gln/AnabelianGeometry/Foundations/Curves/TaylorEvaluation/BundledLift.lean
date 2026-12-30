import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TaylorEvaluation.SeparableRelation

noncomputable section

namespace PadicSections
namespace G

open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

structure VEvLift (x f : F) (L : ℕ) where
  M : Polynomial k[X]
  hE0 : vEvTayL_E (algebraMap k F) x f M = 0
  hu : vEvTayL_E (algebraMap k F) x f (derivative M) ≠ 0
  R : Subalgebra k F
  hR : R = Algebra.adjoin k {x, f, (vEvTayL_E (algebraMap k F) x f (derivative M))⁻¹}
  hx : x ∈ R
  hf : f ∈ R
  a : (↥R)[X]
  ha0 : a.coeff 0 = ⟨f, hf⟩
  hdiv : X ^ (L + 1) ∣ (vEvTayL_G (algebraMap k R) ⟨x, hx⟩ M).eval a

theorem vEvLift_ex (x f : F) [Algebra.IsSeparable (IntermediateField.adjoin k {x}) F] (L : ℕ) :
    Nonempty (VEvLift (k := k) x f L) := by
  obtain ⟨M, h0, h1⟩ := vEvSep_rel (k := k) x f
  set u := vEvTayL_E (algebraMap k F) x f (derivative M) with hu
  set R := Algebra.adjoin k ({x, f, u⁻¹} : Set F) with hR
  have hx : x ∈ R := Algebra.subset_adjoin (by simp)
  have hf : f ∈ R := Algebra.subset_adjoin (by simp)
  have hi : u⁻¹ ∈ R := Algebra.subset_adjoin (by simp)
  have hval : (R.val : ↥R →+* F).comp (algebraMap k R) = algebraMap k F := by
    ext c; rfl
  have hinj : Function.Injective (R.val : ↥R →+* F) := Subtype.val_injective
  have e0 : vEvTayL_E (algebraMap k R) ⟨x, hx⟩ ⟨f, hf⟩ M = 0 := by
    apply hinj
    rw [vEvTayL_E_map, hval, map_zero]
    exact h0
  have e1 : vEvTayL_E (algebraMap k R) ⟨x, hx⟩ ⟨f, hf⟩ (derivative M) * ⟨u⁻¹, hi⟩ = 1 := by
    apply hinj
    rw [map_mul, vEvTayL_E_map, hval, map_one]
    exact mul_inv_cancel₀ h1
  obtain ⟨a, ha0, hdiv⟩ := vEvTayL_lift (algebraMap k R) ⟨x, hx⟩ ⟨f, hf⟩ ⟨u⁻¹, hi⟩ M e0 e1 L
  exact ⟨⟨M, h0, h1, R, hR, hx, hf, a, ha0, hdiv⟩⟩

end G
end PadicSections

end

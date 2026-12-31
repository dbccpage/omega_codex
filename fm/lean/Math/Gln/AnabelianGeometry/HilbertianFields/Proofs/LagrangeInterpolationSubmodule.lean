import Mathlib
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs.LagrangeInterpolation₂
open Polynomial
open scoped Classical
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem eval_lagrange_interpolate_algebraMap (S : Finset K) (r : K → Ω) (c : K) : (Lagrange.interpolate S (algebraMap K Ω) r).eval (algebraMap K Ω c) =
    ∑ s ∈ S, (∏ j ∈ S.erase s, (s - j)⁻¹ * (c - j)) • r s := by
  rw [Lagrange.interpolate_apply, eval_finset_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_mul, eval_C, eval_prod, eval_sub, eval_X, Algebra.smul_def, map_prod, map_mul,
    map_inv₀, map_sub]
  exact mul_comm _ _

theorem sub_lagrange_interpolate_mem (S : Finset K) (ξ : K → Ω) (W : Submodule K Ω) (Y : Polynomial Ω) (d : Y.natDegree < S.card) (c : K)
    (hc : ξ c - Y.eval (algebraMap K Ω c) ∈ W) (h : ∀ s ∈ S, ξ s - Y.eval (algebraMap K Ω s) ∈ W) :
    ξ c - (Lagrange.interpolate S (algebraMap K Ω) ξ).eval (algebraMap K Ω c) ∈ W := by
  have e := Lagrange.eq_interpolate (s := S) (v := algebraMap K Ω) (f := Y) (algebraMap K Ω).injective.injOn
    (degree_le_natDegree.trans_lt (by exact_mod_cast d))
  have e' := congrArg (eval (algebraMap K Ω c)) e
  rw [eval_lagrange_interpolate_algebraMap] at e'
  have m := W.sub_mem hc (W.sum_mem fun s hs => W.smul_mem (∏ j ∈ S.erase s, (s - j)⁻¹ * (c - j)) (h s hs))
  simp only [smul_sub, Finset.sum_sub_distrib] at m
  rw [← e', sub_sub_sub_cancel_right] at m
  rwa [eval_lagrange_interpolate_algebraMap]
end HilbertianFields.HilbertianProofs.LagrangeInterpolation₂

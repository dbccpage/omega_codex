import Mathlib
set_option autoImplicit false
open Polynomial
namespace HilbertianFields.HilbertianProofs.RootDescent
variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem eval_substitution_eq_aevalAeval (x : E) (ψ : E[X]) (h : K[X][X]) :
    (h.eval₂ (mapRingHom (algebraMap K E)) ψ).eval x = aevalAeval x (ψ.eval x) h := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, eval_add, hp, hq, map_add]
  | monomial n a =>
    rw [eval₂_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow, eval_mul, eval_pow, coe_mapRingHom, eval_map_algebraMap]
    simp

theorem substitution_comp_eq_zero_of_infinite_zeros (S : Set K) (t : E) (φ : E[X]) (h : K[X][X]) (hS : S.Infinite) (ht : t ≠ 0)
    (h0 : ∀ c ∈ S, aevalAeval (c • t) (φ.eval (algebraMap K E c)) h = 0) :
    h.eval₂ (mapRingHom (algebraMap K E)) (φ.comp (C t⁻¹ * X)) = 0 := by
  apply eq_zero_of_infinite_isRoot
  refine (hS.image (f := fun c : K => c • t) (smul_left_injective K ht).injOn).mono ?_
  rintro _ ⟨c, hc, rfl⟩
  show Polynomial.eval _ _ = 0
  rw [eval_substitution_eq_aevalAeval, eval_comp, eval_mul, eval_C, eval_X, ← h0 c hc]
  congr 3
  show t⁻¹ * (c • t) = _
  rw [Algebra.smul_def, mul_comm, mul_inv_cancel_right₀ ht]

attribute [local instance] Polynomial.algebra in
theorem exists_isRoot_of_algebraically_closed_in (ψ : E[X]) (h : K[X][X]) (hK : ∀ z : E, IsAlgebraic K z → z ∈ Set.range (algebraMap K E)) (hm : h.Monic)
    (h0 : h.eval₂ (mapRingHom (algebraMap K E)) ψ = 0) : ∃ P : K[X], h.IsRoot P := by
  have h1 : IsIntegral K[X] ψ := ⟨h, hm, h0⟩
  obtain ⟨P, rfl⟩ := (mem_lifts ψ).mp ((lifts_iff_coeff_lifts (f := algebraMap K E) ψ).mpr fun n =>
    hK _ (isIntegral_iff_isIntegral_coeff.mp h1 n).isAlgebraic)
  refine ⟨P, map_injective (algebraMap K E) (algebraMap K E).injective ?_⟩
  rw [Polynomial.map_zero, ← h0]
  exact (eval₂_hom (mapRingHom (algebraMap K E)) P).symm

end HilbertianFields.HilbertianProofs.RootDescent

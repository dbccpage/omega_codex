import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.OrderAtAffinePlaces

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPrincipalDivisors

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem x_ne_zero (C : KCurve K F f) : C.x ≠ 0 := by
  intro h
  have := tr_eq_zero C (p := X) (by simp [h])
  exact X_ne_zero this

theorem refl_eval (C : KCurve K F f) (N : ℕ) (p : K[X]) (hp : p.natDegree ≤ N) :
    aeval C.x⁻¹ (reflect N p) * C.x ^ N = aeval C.x p := by
  let _ := invertibleOfNonzero (x_ne_zero C)
  have := eval₂_reflect_mul_pow (algebraMap K F) C.x N p hp
  rw [invOf_eq_inv] at this
  simpa [aeval_def] using this

theorem refl_eval' (C : KCurve K F f) (N : ℕ) (p : K[X]) (hp : p.natDegree ≤ N) :
    aeval C.x⁻¹ (reflect N p) = aeval C.x p * C.x⁻¹ ^ N := by
  rw [← refl_eval C N p hp, mul_assoc, ← mul_pow, mul_inv_cancel₀ (x_ne_zero C), one_pow,
    mul_one]

theorem secondChart_sq_eq_aeval_reflect (C : KCurve K F f) (d : ℕ) (hf : f.natDegree ≤ 2 * d) :
    (C.y / C.x ^ d) ^ 2 = aeval C.x⁻¹ (reflect (2 * d) f) := by
  rw [refl_eval' C _ f hf, div_pow, ← C.eq, div_eq_mul_inv, inv_pow, ← pow_mul, mul_comm d 2]

theorem on_inf (C : KCurve K F f) (g : ℕ) (hf : f.natDegree ≤ 2 * g + 2) (V : B.HPlace K F)
    {w : K} (h : C.IsSecondChartPoint g V 0 w) : w ^ 2 = f.coeff (2 * g + 2) := by
  have hu : V.1.valuation (C.x⁻¹ - algebraMap K F 0) < 1 := h.1
  have hf' : f.natDegree ≤ 2 * (g + 1) := by omega
  have hw := mem_of_sub V h.2
  have h1 := sub_eval_lt V hu (reflect (2 * (g + 1)) f)
  rw [← secondChart_sq_eq_aeval_reflect C (g + 1) hf', ← coeff_zero_eq_eval_zero, coeff_reflect, revAt_le (Nat.zero_le _),
    Nat.sub_zero, show 2 * (g + 1) = 2 * g + 2 by ring] at h1
  have h2 : V.1.valuation ((C.y / C.x ^ (g + 1)) ^ 2 - algebraMap K F (w ^ 2)) < 1 := by
    have e : (C.y / C.x ^ (g + 1)) ^ 2 - algebraMap K F (w ^ 2) =
        (C.y / C.x ^ (g + 1) - algebraMap K F w) * (C.y / C.x ^ (g + 1) + algebraMap K F w) := by
      rw [map_pow]; ring
    rw [e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).2
      (V.1.add_mem _ _ hw (V.2.1 w)))) h.2
  have e : algebraMap K F (w ^ 2 - f.coeff (2 * g + 2)) =
      ((C.y / C.x ^ (g + 1)) ^ 2 - algebraMap K F (f.coeff (2 * g + 2))) -
        ((C.y / C.x ^ (g + 1)) ^ 2 - algebraMap K F (w ^ 2)) := by
    rw [map_sub]; ring
  have h3 : V.1.valuation (algebraMap K F (w ^ 2 - f.coeff (2 * g + 2))) < 1 := by
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 h2)
  exact sub_eq_zero.1 (const_eq_zero V h3)

end HyperellipticPrincipalDivisors
end K
end PadicSections

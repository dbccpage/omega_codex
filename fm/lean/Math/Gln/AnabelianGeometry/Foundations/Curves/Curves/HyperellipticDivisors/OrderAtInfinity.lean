import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.SecondChart

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace HyperellipticPrincipalDivisors

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F] {f : K[X]}

theorem ord_inf [IsAlgClosed K] (C : KCurve K F f) (hf : Squarefree f) (hd : 1 ≤ f.natDegree)
    (g : ℕ) (hfd : f.natDegree ≤ 2 * (g + 1)) (V : B.HPlace K F) {t : F} (ht : B.IsUnif V t)
    {e : ℕ} (hu : V.1.valuation C.x⁻¹ < 1) (he : V.1.valuation C.x⁻¹ = V.1.valuation t ^ e)
    (hw : C.y / C.x ^ (g + 1) ∈ V.1) {p q : K[X]}
    (hs : aeval C.x p + aeval C.x q * C.y ≠ 0) :
    ∃ n : ℤ, V.1.valuation (aeval C.x p + aeval C.x q * C.y) = V.1.valuation t ^ n := by
  have hP : aeval C.x⁻¹ (reflect (p.natDegree + q.natDegree + (g + 1)) p) =
      aeval C.x p * C.x⁻¹ ^ (p.natDegree + q.natDegree + (g + 1)) :=
    refl_eval' C _ p (by omega)
  have hQ : aeval C.x⁻¹ (reflect (p.natDegree + q.natDegree) q) =
      aeval C.x q * C.x⁻¹ ^ (p.natDegree + q.natDegree) :=
    refl_eval' C _ q (by omega)
  have hz : aeval C.x⁻¹ (reflect (p.natDegree + q.natDegree + (g + 1)) p) +
      aeval C.x⁻¹ (reflect (p.natDegree + q.natDegree) q) * (C.y / C.x ^ (g + 1)) =
      (aeval C.x p + aeval C.x q * C.y) * C.x⁻¹ ^ (p.natDegree + q.natDegree + (g + 1)) := by
    rw [hP, hQ, div_eq_mul_inv, ← inv_pow]; ring
  have hz' : aeval C.x⁻¹ (reflect (p.natDegree + q.natDegree + (g + 1)) p) -
      aeval C.x⁻¹ (reflect (p.natDegree + q.natDegree) q) * (C.y / C.x ^ (g + 1)) =
      (aeval C.x p - aeval C.x q * C.y) * C.x⁻¹ ^ (p.natDegree + q.natDegree + (g + 1)) := by
    rw [hP, hQ, div_eq_mul_inv, ← inv_pow]; ring
  have hzz : (aeval C.x⁻¹ (reflect (p.natDegree + q.natDegree + (g + 1)) p) +
      aeval C.x⁻¹ (reflect (p.natDegree + q.natDegree) q) * (C.y / C.x ^ (g + 1))) *
      (aeval C.x⁻¹ (reflect (p.natDegree + q.natDegree + (g + 1)) p) -
      aeval C.x⁻¹ (reflect (p.natDegree + q.natDegree) q) * (C.y / C.x ^ (g + 1))) =
      aeval C.x⁻¹ ((reflect (p.natDegree + q.natDegree + (g + 1)) p) ^ 2 -
        (reflect (p.natDegree + q.natDegree) q) ^ 2 * reflect (2 * (g + 1)) f) := by
    simp only [map_sub, map_mul, map_pow, ← secondChart_sq_eq_aeval_reflect C (g + 1) hfd]; ring
  have hu0 : C.x⁻¹ ≠ 0 := inv_ne_zero (x_ne_zero C)
  have hT : (reflect (p.natDegree + q.natDegree + (g + 1)) p) ^ 2 -
      (reflect (p.natDegree + q.natDegree) q) ^ 2 * reflect (2 * (g + 1)) f ≠ 0 := by
    intro h0
    rw [h0, map_zero, hz, hz'] at hzz
    exact mul_ne_zero (mul_ne_zero hs (pow_ne_zero _ hu0))
      (mul_ne_zero (conj_ne_zero C hf hd hs) (pow_ne_zero _ hu0)) hzz
  have hu' : V.1.valuation (C.x⁻¹ - algebraMap K F 0) < 1 := by simpa using hu
  have hv := val_aeval V hu' hT
  rw [map_zero, sub_zero, he, ← pow_mul, ← hzz, map_mul] at hv
  have hum : C.x⁻¹ ∈ V.1 := (V.1.valuation_le_one_iff _).1 hu.le
  have m1 : aeval C.x⁻¹ (reflect (p.natDegree + q.natDegree + (g + 1)) p) +
      aeval C.x⁻¹ (reflect (p.natDegree + q.natDegree) q) * (C.y / C.x ^ (g + 1)) ∈ V.1 :=
    V.1.add_mem _ _ (aeval_mem V hum _) (V.1.mul_mem _ _ (aeval_mem V hum _) hw)
  have m2 : aeval C.x⁻¹ (reflect (p.natDegree + q.natDegree + (g + 1)) p) -
      aeval C.x⁻¹ (reflect (p.natDegree + q.natDegree) q) * (C.y / C.x ^ (g + 1)) ∈ V.1 :=
    V.1.sub_mem (aeval_mem V hum _) (V.1.mul_mem _ _ (aeval_mem V hum _) hw)
  obtain ⟨k, -, hk⟩ := pow_of_mul V ht _ _ _ ((V.1.valuation_le_one_iff _).2 m1)
    ((V.1.valuation_le_one_iff _).2 m2) hv
  rw [hz] at hk
  have h0 := B.Voc_unif_ne_zero V ht
  refine ⟨(k : ℤ) - ((e * (p.natDegree + q.natDegree + (g + 1)) : ℕ) : ℤ), ?_⟩
  rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast, ← hk, pow_mul, ← he, map_mul, map_pow,
    mul_div_assoc, div_self (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hu0)), mul_one]

end HyperellipticPrincipalDivisors
end K
end PadicSections

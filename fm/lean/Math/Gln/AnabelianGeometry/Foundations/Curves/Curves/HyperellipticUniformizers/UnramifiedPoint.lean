import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticUniformizers.FactorizationOfFunctions

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem factorsAsPowMulUnit_x_sub {X0 Y0 : F} {P : K[X]} {a b : K} (heq : Y0 ^ 2 = aeval X0 P) (hb : b ≠ 0)
    (h2 : (2 : K) ≠ 0) (ht : X0 - algebraMap K F a ≠ 0) (A B : K[X])
    (hab : ¬ (A.eval a = 0 ∧ B.eval a = 0)) (hr : aeval X0 A + aeval X0 B * Y0 ≠ 0) :
    FactorsAsPowMulUnitAtPoint X0 Y0 a b (X0 - algebraMap K F a) (aeval X0 A + aeval X0 B * Y0) := by
  have hx := factorsAsPowMulUnitAtPoint_t (X0 := X0) (Y0 := Y0) (a := a) (b := b) (X0 - algebraMap K F a)
  by_cases hev : A.eval a + B.eval a * b = 0
  · have hB : B.eval a ≠ 0 := fun h => hab ⟨by rw [h] at hev; simpa using hev, h⟩
    have hcv : A.eval a + (-B).eval a * b ≠ 0 := by
      rw [eval_neg]; intro h
      exact mul_ne_zero (mul_ne_zero h2 hB) hb (by linear_combination hev - h)
    have hcg := isUnitAtPoint_of_value_ne_zero (X0 := X0) (Y0 := Y0) A (-B) hcv
    by_cases hc0 : aeval X0 A + aeval X0 (-B) * Y0 = 0
    · have hA : aeval X0 A = aeval X0 B * Y0 := by
        rw [map_neg] at hc0; linear_combination hc0
      have hBX : aeval X0 B ≠ 0 := by
        intro h0; apply hr; rw [hA, h0]; ring
      have e : aeval X0 A + aeval X0 B * Y0 = aeval X0 (C (2 : K)) * (aeval X0 B *
          (aeval X0 (0 : K[X]) + aeval X0 (1 : K[X]) * Y0)) := by
        rw [hA, aeval_C, map_zero, map_one, map_ofNat]; ring
      rw [e]
      refine factorsAsPowMulUnitAtPoint_mul ht (factorsAsPowMulUnitAtPoint_good (isUnitAtPoint_poly _ (by simpa using h2)))
        (factorsAsPowMulUnitAtPoint_mul ht (factorsAsPowMulUnitAtPoint_poly ht hx B hBX) (factorsAsPowMulUnitAtPoint_good (isUnitAtPoint_of_value_ne_zero _ _ ?_)))
      simpa using hb
    · have e : (aeval X0 A + aeval X0 B * Y0) * (aeval X0 A + aeval X0 (-B) * Y0) =
          aeval X0 (A ^ 2 - B ^ 2 * P) := by
        simp only [map_sub, map_mul, map_pow, map_neg]
        linear_combination (-(aeval X0 B) ^ 2) * heq
      have hN : aeval X0 (A ^ 2 - B ^ 2 * P) ≠ 0 := by rw [← e]; exact mul_ne_zero hr hc0
      rw [← mul_inv_cancel_right₀ hc0 (aeval X0 A + aeval X0 B * Y0), e]
      exact factorsAsPowMulUnitAtPoint_mul ht (factorsAsPowMulUnitAtPoint_poly ht hx _ hN) (factorsAsPowMulUnitAtPoint_inv (factorsAsPowMulUnitAtPoint_good hcg))
  · exact factorsAsPowMulUnitAtPoint_good (isUnitAtPoint_of_value_ne_zero A B hev)

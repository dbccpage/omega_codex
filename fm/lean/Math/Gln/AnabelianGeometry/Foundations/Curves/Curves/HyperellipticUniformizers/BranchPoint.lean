import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticUniformizers.FactorizationOfFunctions

noncomputable section

open Polynomial

namespace PadicSections
namespace K

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem factorsAsPowMulUnitAtPoint_branch_point {X0 Y0 : F} {P P1 : K[X]} {a : K} (heq : Y0 ^ 2 = aeval X0 P)
    (hP : P = (X - C a) * P1) (hP1 : P1.eval a ≠ 0) (hY : Y0 ≠ 0) :
    aeval X0 P1 ≠ 0 ∧ Y0 ^ 2 = (X0 - algebraMap K F a) * aeval X0 P1 ∧
      FactorsAsPowMulUnitAtPoint X0 Y0 a 0 Y0 (X0 - algebraMap K F a) := by
  have hY2 : Y0 ^ 2 = (X0 - algebraMap K F a) * aeval X0 P1 := by
    rw [heq, hP]; simp only [map_mul, map_sub, aeval_X, aeval_C]
  have hP1X : aeval X0 P1 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hY2; exact hY (pow_eq_zero_iff two_ne_zero |>.1 hY2)
  refine ⟨hP1X, hY2, 2, (aeval X0 P1)⁻¹, isUnitAtPoint_inv (isUnitAtPoint_poly P1 hP1), ?_⟩
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, hY2, mul_assoc, mul_inv_cancel₀ hP1X,
    mul_one]

theorem factorsAsPowMulUnit_y {X0 Y0 : F} {P P1 : K[X]} {a : K} (heq : Y0 ^ 2 = aeval X0 P)
    (hP : P = (X - C a) * P1) (hP1 : P1.eval a ≠ 0) (hY : Y0 ≠ 0) (A B : K[X])
    (hab : ¬ (A.eval a = 0 ∧ B.eval a = 0)) (hr : aeval X0 A + aeval X0 B * Y0 ≠ 0) :
    FactorsAsPowMulUnitAtPoint X0 Y0 a 0 Y0 (aeval X0 A + aeval X0 B * Y0) := by
  obtain ⟨hP1X, hY2, -⟩ := factorsAsPowMulUnitAtPoint_branch_point heq hP hP1 hY
  by_cases hA : A.eval a = 0
  · have hB : B.eval a ≠ 0 := fun h => hab ⟨hA, h⟩
    obtain ⟨A1, hA1⟩ := dvd_iff_isRoot.2 hA
    have hg := isUnitAtPoint_of_value_ne_zero (X0 := X0) (Y0 := Y0) (B * P1) A1
      (show (B * P1).eval a + A1.eval a * 0 ≠ 0 by rw [eval_mul, mul_zero, add_zero]; exact mul_ne_zero hB hP1)
    have hinv : aeval X0 P1 * (aeval X0 P1)⁻¹ = 1 := mul_inv_cancel₀ hP1X
    have e : aeval X0 A + aeval X0 B * Y0 =
        Y0 * ((aeval X0 (B * P1) + aeval X0 A1 * Y0) * (aeval X0 P1)⁻¹) := by
      rw [hA1]; simp only [map_mul, map_sub, aeval_X, aeval_C]
      linear_combination (-(aeval X0 B * Y0) - aeval X0 A1 * (X0 - algebraMap K F a)) * hinv -
        aeval X0 A1 * (aeval X0 P1)⁻¹ * hY2
    rw [e]
    exact factorsAsPowMulUnitAtPoint_mul hY (factorsAsPowMulUnitAtPoint_t Y0)
      (factorsAsPowMulUnitAtPoint_good (isUnitAtPoint_mul hg (isUnitAtPoint_inv (isUnitAtPoint_poly P1 hP1))))
  · exact factorsAsPowMulUnitAtPoint_good (isUnitAtPoint_of_value_ne_zero A B (by rw [mul_zero, add_zero]; exact hA))

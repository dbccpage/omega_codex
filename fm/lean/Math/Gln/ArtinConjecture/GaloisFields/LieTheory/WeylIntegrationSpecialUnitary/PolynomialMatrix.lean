import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.Rotations
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Finsupp.Antidiagonal
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open Matrix MvPolynomial
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments
variable {N : ℕ}

namespace Finset
export _root_.Finset.HasAntidiagonal (antidiagonal)
end Finset

abbrev BivariateComplexPolynomial := MvPolynomial (Fin 2) ℂ
def cm (m : Fin 2 →₀ ℕ) (M : Matrix (Fin N) (Fin N) BivariateComplexPolynomial) : Matrix (Fin N) (Fin N) ℂ := M.map (coeff m)

theorem cm_mul (m : Fin 2 →₀ ℕ) (U V : Matrix (Fin N) (Fin N) BivariateComplexPolynomial) :
    cm m (U * V) = ∑ p ∈ Finset.antidiagonal m, cm p.1 U * cm p.2 V := by
  ext i j
  simp only [cm, Matrix.map_apply, Matrix.mul_apply, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_mul, Matrix.sum_apply]
  rw [Finset.sum_comm]

theorem sum_anti {M : Type} [AddCommMonoid M] (i : Fin 2) (n : ℕ) (f : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) → M) :
    ∑ p ∈ Finset.antidiagonal (Finsupp.single i n), f p =
      ∑ p ∈ Finset.antidiagonal n, f (Finsupp.single i p.1, Finsupp.single i p.2) := by
  rw [Finsupp.antidiagonal_single, Finset.sum_map]; rfl

theorem sum_antidiagonal_single_one {M : Type} [AddCommMonoid M] (i : Fin 2) (f : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) → M) :
    ∑ p ∈ Finset.antidiagonal (Finsupp.single i 1), f p = f (0, Finsupp.single i 1) + f (Finsupp.single i 1, 0) := by
  rw [sum_anti]; simp [Finset.Nat.sum_antidiagonal_succ]

theorem sum_antidiagonal_single_zero_two {M : Type} [AddCommMonoid M] (f : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) → M) :
    ∑ p ∈ Finset.antidiagonal (Finsupp.single (0 : Fin 2) 2), f p =
      f (0, Finsupp.single 0 2) + f (Finsupp.single 0 1, Finsupp.single 0 1) + f (Finsupp.single 0 2, 0) := by
  rw [sum_anti]; simp [Finset.Nat.sum_antidiagonal_succ, add_assoc]; rw [← Finsupp.single_add]

theorem cm_add (m : Fin 2 →₀ ℕ) (U V : Matrix (Fin N) (Fin N) BivariateComplexPolynomial) : cm m (U + V) = cm m U + cm m V := by
  ext i j; simp [cm]

theorem cm_C (m : Fin 2 →₀ ℕ) (M : Matrix (Fin N) (Fin N) ℂ) : cm m (M.map C) = if m = 0 then M else 0 := by
  ext i j; simp only [cm, Matrix.map_apply, CompatibilityTheory.MvPolynomial.coeff_C]; by_cases h : m = 0 <;> simp [h, eq_comm]

theorem coeffMatrix_X_smul_map_C (i : Fin 2) (m : Fin 2 →₀ ℕ) (M : Matrix (Fin N) (Fin N) ℂ) :
    cm m ((X i : BivariateComplexPolynomial) • M.map C) = if m = Finsupp.single i 1 then M else 0 := by
  ext a b
  simp only [cm, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm, CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_X']
  by_cases h : m = Finsupp.single i 1 <;> simp [h, eq_comm]

def QuadraticPolynomialMatrix (Y h : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) BivariateComplexPolynomial :=
  h.map C + (X 0 : BivariateComplexPolynomial) • (Y * h).map C + (X 1 : BivariateComplexPolynomial) • (Y * Y * h).map C

theorem s01 : Finsupp.single (0 : Fin 2) 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
theorem s11 : Finsupp.single (1 : Fin 2) 1 ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
theorem s02 : Finsupp.single (0 : Fin 2) 2 ≠ 0 := Finsupp.single_ne_zero.2 two_ne_zero
theorem s0_1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by simp [Finsupp.single_eq_single_iff]
theorem single_zero_two_ne_single_zero_one : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 0 1 := by simp [Finsupp.single_eq_single_iff]
theorem single_zero_two_ne_single_one_one : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 1 := by simp [Finsupp.single_eq_single_iff]

section W
variable (Y h : Matrix (Fin N) (Fin N) ℂ)
theorem coeffMatrix_zero_jetMatrix : cm 0 (QuadraticPolynomialMatrix Y h) = h := by
  rw [QuadraticPolynomialMatrix, cm_add, cm_add, cm_C, coeffMatrix_X_smul_map_C, coeffMatrix_X_smul_map_C]; simp [s01.symm, s11.symm]
theorem coeff_single_zero_one : cm (Finsupp.single 0 1) (QuadraticPolynomialMatrix Y h) = Y * h := by
  rw [QuadraticPolynomialMatrix, cm_add, cm_add, cm_C, coeffMatrix_X_smul_map_C, coeffMatrix_X_smul_map_C]; simp [s01, s0_1]
theorem coeff_single_one_one : cm (Finsupp.single 1 1) (QuadraticPolynomialMatrix Y h) = Y * Y * h := by
  rw [QuadraticPolynomialMatrix, cm_add, cm_add, cm_C, coeffMatrix_X_smul_map_C, coeffMatrix_X_smul_map_C]; simp [s11, s0_1.symm]
theorem coeff_single_zero_two : cm (Finsupp.single 0 2) (QuadraticPolynomialMatrix Y h) = 0 := by
  rw [QuadraticPolynomialMatrix, cm_add, cm_add, cm_C, coeffMatrix_X_smul_map_C, coeffMatrix_X_smul_map_C]; simp [s02, single_zero_two_ne_single_zero_one, single_zero_two_ne_single_one_one]

theorem U0 (k : ℕ) : cm 0 (QuadraticPolynomialMatrix Y h ^ k) = h ^ k := by
  induction k with
  | zero => ext i j; simp [cm, Matrix.one_apply]; split_ifs <;> simp
  | succ k ih => rw [pow_succ, cm_mul, Finsupp.antidiagonal_zero]; simp [ih, coeffMatrix_zero_jetMatrix, pow_succ]

theorem coeff_single_zero_curve_pow (k : ℕ) : cm (Finsupp.single 0 1) (QuadraticPolynomialMatrix Y h ^ k) = ∑ p ∈ Finset.range k, h ^ p * Y * h ^ (k - p) := by
  induction k with
  | zero => ext i j; simp [cm, Matrix.one_apply]; split_ifs <;> simp [coeff_one, s01.symm]
  | succ k ih =>
    rw [pow_succ, cm_mul, sum_antidiagonal_single_one, U0, ih, coeffMatrix_zero_jetMatrix, coeff_single_zero_one, Finset.sum_range_succ, Finset.sum_mul]
    rw [add_comm]; congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      have : k + 1 - p = (k - p) + 1 := by have := Finset.mem_range.1 hp; omega
      rw [this, pow_succ, Matrix.mul_assoc]
    · simp [Matrix.mul_assoc]

theorem coeff_single_one_curve_pow (k : ℕ) : cm (Finsupp.single 1 1) (QuadraticPolynomialMatrix Y h ^ k) = ∑ p ∈ Finset.range k, h ^ p * (Y * Y) * h ^ (k - p) := by
  induction k with
  | zero => ext i j; simp [cm, Matrix.one_apply]; split_ifs <;> simp [coeff_one, s11.symm]
  | succ k ih =>
    rw [pow_succ, cm_mul, sum_antidiagonal_single_one, U0, ih, coeffMatrix_zero_jetMatrix, coeff_single_one_one, Finset.sum_range_succ, Finset.sum_mul]
    rw [add_comm]; congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      have : k + 1 - p = (k - p) + 1 := by have := Finset.mem_range.1 hp; omega
      rw [this, pow_succ, Matrix.mul_assoc]
    · simp [Matrix.mul_assoc]

theorem Uaa (k : ℕ) : cm (Finsupp.single 0 2) (QuadraticPolynomialMatrix Y h ^ k) =
    ∑ q ∈ Finset.range k, ∑ p ∈ Finset.range q, h ^ p * Y * h ^ (q - p) * Y * h ^ (k - q) := by
  induction k with
  | zero => ext i j; simp [cm, Matrix.one_apply]; split_ifs <;> simp [coeff_one, s02.symm]
  | succ k ih =>
    rw [pow_succ, cm_mul, sum_antidiagonal_single_zero_two, U0, ih, coeff_single_zero_curve_pow, coeffMatrix_zero_jetMatrix, coeff_single_zero_one, coeff_single_zero_two, Matrix.mul_zero, zero_add,
      Finset.sum_range_succ (n := k)]
    have e1 : (∑ q ∈ Finset.range k, ∑ p ∈ Finset.range q, h ^ p * Y * h ^ (q - p) * Y * h ^ (k - q)) * h =
        ∑ q ∈ Finset.range k, ∑ p ∈ Finset.range q, h ^ p * Y * h ^ (q - p) * Y * h ^ (k + 1 - q) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
      have : k + 1 - q = (k - q) + 1 := by have := Finset.mem_range.1 hq; omega
      rw [this, pow_succ, Matrix.mul_assoc]
    have e2 : (∑ p ∈ Finset.range k, h ^ p * Y * h ^ (k - p)) * (Y * h) =
        ∑ p ∈ Finset.range k, h ^ p * Y * h ^ (k - p) * Y * h ^ (k + 1 - k) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
      simp [Matrix.mul_assoc]
    rw [e1, e2, add_comm]
end W
end ArtinGaloisProofs.SpecialUnitaryWeylMoments

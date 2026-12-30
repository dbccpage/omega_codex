import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.JacobsonFormula.IteratedLeibniz
import Gln.AnabelianGeometry.Foundations.Algebra.JacobsonFormula.Coefficient
import Gln.AnabelianGeometry.Foundations.Algebra.JacobsonFormula.InverseFactorial

namespace PadicSections
namespace G

open Polynomial Finset

variable {A : Type} [CommRing A]

noncomputable def truncTaylorPoly (p : ℕ) (D : Derivation ℤ A A) (a : A) : A[X] :=
  ∑ i ∈ range p, monomial i (invFactorial A i * (⇑D)^[i] a)

theorem coeff_truncTaylorPoly (p : ℕ) (D : Derivation ℤ A A) (a : A) (n : ℕ) :
    (truncTaylorPoly p D a).coeff n = if n < p then invFactorial A n * (⇑D)^[n] a else 0 := by
  simp [truncTaylorPoly, finsetSum_coeff, coeff_monomial]

theorem derivation_iterate_zero (D : Derivation ℤ A A) (k : ℕ) : (⇑D)^[k] (0 : A) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem X_pow_dvd_truncTaylorPoly_mul_sub (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation ℤ A A) (a b : A) :
    X ^ p ∣ truncTaylorPoly p D (a * b) - truncTaylorPoly p D a * truncTaylorPoly p D b := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, coeff_mul, coeff_truncTaylorPoly, if_pos hd, derivation_iterate_leibniz, mul_sum, sub_eq_zero]
  apply sum_congr rfl
  intro ij hij
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
  rw [coeff_truncTaylorPoly, coeff_truncTaylorPoly, if_pos (by omega), if_pos (by omega), nsmul_eq_mul]
  have hw := invFactorial_mul_invFactorial (A := A) p (i := ij.1) (j := ij.2) (by omega)
  rw [hij] at hw
  linear_combination (-((⇑D)^[ij.1] a * (⇑D)^[ij.2] b)) * hw

theorem X_pow_dvd_truncTaylorPoly_derivation_sub_derivative (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation ℤ A A)
    (hD : ∀ a : A, (⇑D)^[p] a = 0) (a : A) :
    X ^ p ∣ truncTaylorPoly p D (D a) - derivative (truncTaylorPoly p D a) := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, coeff_derivative, coeff_truncTaylorPoly, coeff_truncTaylorPoly, if_pos hd,
    ← Function.iterate_succ_apply, sub_eq_zero]
  by_cases h : d + 1 < p
  · rw [if_pos h, invFactorial_eq_succ_mul p h]; ring
  · rw [if_neg h, zero_mul]
    have : d + 1 = p := by omega
    rw [Nat.succ_eq_add_one, this, hD, mul_zero]

theorem X_pow_dvd_truncTaylorPoly_one_sub_one (p : ℕ) [Fact p.Prime] [CharP A p] (D : Derivation ℤ A A) :
    X ^ p ∣ truncTaylorPoly p D 1 - 1 := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, coeff_truncTaylorPoly, if_pos hd, coeff_one]
  rcases d with _ | k
  · simp [invFactorial_zero]
  · rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero, derivation_iterate_zero]
    simp

end G
end PadicSections

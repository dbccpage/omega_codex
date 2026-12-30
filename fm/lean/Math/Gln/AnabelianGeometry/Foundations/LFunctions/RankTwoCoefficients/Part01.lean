import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.DivisorFunction

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open PowerSeries in
theorem one_sub_C_mul_X_mul_geometric {R : Type} [CommRing R] (a : R) :
    (1 - C a * X) * mk (fun n => a ^ n) = 1 := by
  ext n
  rcases n with _ | n
  · simp
  · rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_succ_X_mul]
    simp [pow_succ]
    ring

theorem rankTwoCoeff_recursion_scale {R : Type} [CommRing R] (a b c : R) :
    ∀ n, hR (c * a) (c ^ 2 * b) n = c ^ n * hR a b n
  | 0 => by simp [hR]
  | 1 => by simp [hR]
  | n + 2 => by
    rw [hR, hR, rankTwoCoeff_recursion_scale a b c (n + 1), rankTwoCoeff_recursion_scale a b c n]
    ring

open PowerSeries in
theorem completeHomogeneous_pair_eq_recursion {R : Type} [CommRing R] (a b : R) (n : ℕ) :
    hC ({a, b} : Multiset R) n = hR (a + b) (a * b) n := by
  set P : PowerSeries R := mk (fun n => a ^ n) * mk (fun n => b ^ n) with hP
  have hA : ∀ k, hC ({a, b} : Multiset R) k = coeff k P := by
    intro k; simp [hC, hP]
  have key : P - C (a + b) * (X * P) + C (a * b) * (X * (X * P)) = 1 := by
    have h1 := one_sub_C_mul_X_mul_geometric a
    have h2 := one_sub_C_mul_X_mul_geometric b
    have e : ((1 - C a * X) * (1 - C b * X)) * P = 1 := by
      calc ((1 - C a * X) * (1 - C b * X)) * P
          = ((1 - C a * X) * mk (fun n => a ^ n)) * ((1 - C b * X) * mk (fun n => b ^ n)) := by
            rw [hP]; ring
        _ = 1 := by rw [h1, h2, one_mul]
    rw [← e]; simp only [map_add, map_mul]; ring
  have c0 : coeff 0 P = 1 := by
    have := congrArg (coeff 0) key
    simpa [coeff_zero_X_mul] using this
  have c1 : coeff 1 P = a + b := by
    have := congrArg (coeff 1) key
    rw [map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul,
      coeff_zero_X_mul, c0] at this
    simp at this
    linear_combination this
  have hrec : ∀ k, coeff (k + 2) P = (a + b) * coeff (k + 1) P - a * b * coeff k P := by
    intro k
    have := congrArg (coeff (k + 2)) key
    rw [map_add, map_sub, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul,
      coeff_succ_X_mul] at this
    simp at this
    linear_combination this
  have main : ∀ k, coeff k P = hR (a + b) (a * b) k ∧ coeff (k + 1) P = hR (a + b) (a * b) (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨by rw [c0]; rfl, by rw [c1]; rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec, ih.1, ih.2]
      rfl
  rw [hA]; exact (main n).1

end FunctionFieldLFunctionRoots
end G
end PadicSections

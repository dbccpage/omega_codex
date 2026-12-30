import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.CharacterSums.Gauss

namespace PadicSections
namespace G
namespace PowerSeriesLogDerivative

open PowerSeries

set_option linter.deprecated false in
theorem derivativeFun_eq_derivative {R : Type} [CommRing R] (f : PowerSeries R) :
    PowerSeries.derivativeFun f = PowerSeries.derivative (R := R) f := rfl

theorem logDerivative_mul₂ {R : Type} [CommRing R] (Λ Λ' : PowerSeries R) (s s' : ℕ → R)
    (h : PadicSections.G.EulerProductAndPowerSums.HasLogDerivativePowerSums Λ s) (h' : PadicSections.G.EulerProductAndPowerSums.HasLogDerivativePowerSums Λ' s') : PadicSections.G.EulerProductAndPowerSums.HasLogDerivativePowerSums (Λ * Λ') (s + s') := by
  refine ⟨by rw [map_mul, h.1, h'.1, mul_one], ?_⟩
  have e1 := h.2
  have e2 := h'.2
  rw [derivativeFun_eq_derivative] at e1 e2 ⊢
  have hmk : (PowerSeries.mk fun n => if n = 0 then (0 : R) else (s + s') n) =
      (PowerSeries.mk fun n => if n = 0 then 0 else s n) + PowerSeries.mk fun n => if n = 0 then 0 else s' n := by
    ext n; simp only [PowerSeries.coeff_mk, map_add, Pi.add_apply]; split_ifs <;> simp
  rw [Derivation.leibniz, hmk, smul_eq_mul, smul_eq_mul]
  linear_combination Λ * e2 + Λ' * e1

theorem lg_coeff_succ_recurrence {R : Type} [CommRing R] {Λ : PowerSeries R} {s : ℕ → R} (h : PadicSections.G.EulerProductAndPowerSums.HasLogDerivativePowerSums Λ s) (n : ℕ) :
    ((n + 1 : ℕ) : R) * coeff (n + 1) Λ =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), coeff p.1 Λ * (if p.2 = 0 then 0 else s p.2) := by
  have e := congrArg (coeff (n + 1)) h.2
  rw [derivativeFun_eq_derivative, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at e
  rw [mul_comm, Nat.cast_succ, e]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PowerSeries.coeff_mk]

theorem dvd_factorial_mul_coeff_sub_of_lg {R : Type} [CommRing R] {Λ Λ' : PowerSeries R} {s s' : ℕ → R}
    (h : PadicSections.G.EulerProductAndPowerSums.HasLogDerivativePowerSums Λ s) (h' : PadicSections.G.EulerProductAndPowerSums.HasLogDerivativePowerSums Λ' s') (n : ℕ) (q : R)
    (hq : ∀ i, 1 ≤ i → i ≤ n → q ∣ s i - s' i) :
    ∀ k, k ≤ n → q ∣ (k.factorial : R) * (coeff k Λ - coeff k Λ') := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro hk
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      h.1, h'.1, sub_self, mul_zero]
    exact dvd_zero _
  | succ k =>
    have e : ((k + 1).factorial : R) * (coeff (k + 1) Λ - coeff (k + 1) Λ') =
        (k.factorial : R) * (((k + 1 : ℕ) : R) * coeff (k + 1) Λ - ((k + 1 : ℕ) : R) * coeff (k + 1) Λ') := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [e, lg_coeff_succ_recurrence h, lg_coeff_succ_recurrence h', ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.dvd_sum fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h2 : p.2 = 0
    · simp [h2]
    · simp only [h2, if_false]
      have hi : p.1 ≤ k := by omega
      obtain ⟨t, ht⟩ := Nat.factorial_dvd_factorial hi
      have e2 : (k.factorial : R) * (coeff p.1 Λ * s p.2 - coeff p.1 Λ' * s' p.2) =
          (k.factorial : R) * coeff p.1 Λ * (s p.2 - s' p.2) +
            s' p.2 * (t : R) * ((p.1.factorial : R) * (coeff p.1 Λ - coeff p.1 Λ')) := by
        rw [ht]; push_cast; ring
      rw [e2]
      exact dvd_add (Dvd.dvd.mul_left (hq _ (by omega) (by omega)) _)
        (Dvd.dvd.mul_left (IH _ (by omega) (by omega)) _)

end PowerSeriesLogDerivative
end G
end PadicSections

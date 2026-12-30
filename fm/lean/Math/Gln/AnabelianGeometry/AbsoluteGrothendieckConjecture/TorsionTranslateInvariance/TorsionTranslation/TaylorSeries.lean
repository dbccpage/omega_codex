import Mathlib

namespace AbsoluteGrothendieck.W72.TorsionTranslation
noncomputable section
open PowerSeries

variable {K : Type} [Field K] [CharZero K]

def tuG (v : PowerSeries K → K) (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => v ((derivative (R := K))^[n] f) / (n.factorial : K)

theorem coeff_valueTaylorSeries (v : PowerSeries K → K) (f : PowerSeries K) (n : ℕ) :
    coeff n (tuG v f) = v ((derivative (R := K))^[n] f) / (n.factorial : K) := by
  simp [tuG]

theorem constantCoeff_valueTaylorSeries (v : PowerSeries K → K) (f : PowerSeries K) : constantCoeff (tuG v f) = v f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_valueTaylorSeries]; simp

theorem valueTaylorSeries_derivative (v : PowerSeries K → K) (f : PowerSeries K) :
    tuG v (derivative (R := K) f) = derivative (R := K) (tuG v f) := by
  ext n
  rw [coeff_derivative, coeff_valueTaylorSeries, coeff_valueTaylorSeries, ← Function.iterate_succ_apply, Nat.factorial_succ]
  have h1 : ((n.factorial : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h2 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  field_simp

theorem coeff_succ_eq_of_coeff_derivative {A B : PowerSeries K} (n : ℕ) (h : coeff n (derivative (R := K) A) = coeff n (derivative (R := K) B)) :
    coeff (n + 1) A = coeff (n + 1) B := by
  rw [coeff_derivative, coeff_derivative] at h
  have h2 : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact mul_right_cancel₀ h2 h

theorem iterate_derivative_series_zero (n : ℕ) : (derivative (R := K))^[n] (0 : PowerSeries K) = 0 :=
  Function.iterate_fixed (map_zero _) n

theorem valueTaylorSeries_C (v : PowerSeries K → K) (hv : ∀ c, v (C c) = c) (c : K) : tuG v (C c) = C c := by
  ext n
  rw [coeff_valueTaylorSeries, coeff_C]
  rcases n with _ | n
  · simp [hv]
  · rw [Function.iterate_succ_apply, derivative_C, iterate_derivative_series_zero, ← map_zero (C (R := K)), hv]
    simp

theorem valueTaylorSeries_X (v : PowerSeries K → K) (hv : ∀ c, v (C c) = c) (hX : v X = 0) : tuG v X = X := by
  ext n
  rw [coeff_valueTaylorSeries, coeff_X]
  rcases n with _ | _ | n
  · simp [hX]
  · rw [zero_add, Function.iterate_one, derivative_X, ← map_one (C (R := K)), hv]; simp
  · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_X, ← map_one (C (R := K)),
      derivative_C, iterate_derivative_series_zero, ← map_zero (C (R := K)), hv]
    simp

section Ring
variable (P : PowerSeries K → Prop) (v : PowerSeries K → K)
  (hD : ∀ f, P f → P (derivative (R := K) f))
  (hadd : ∀ f g, P f → P g → v (f + g) = v f + v g)

include hD hadd in
theorem valueTaylorSeries_add : ∀ f g, P f → P g → tuG v (f + g) = tuG v f + tuG v g := by
  intro f g hf hg
  ext n
  induction n generalizing f g with
  | zero => rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_add, constantCoeff_valueTaylorSeries,
      constantCoeff_valueTaylorSeries, constantCoeff_valueTaylorSeries, hadd f g hf hg]
  | succ n ih =>
    apply coeff_succ_eq_of_coeff_derivative
    rw [← valueTaylorSeries_derivative, map_add, ih _ _ (hD f hf) (hD g hg), map_add, map_add, valueTaylorSeries_derivative, valueTaylorSeries_derivative, map_add]

variable (hPadd : ∀ f g, P f → P g → P (f + g)) (hPmul : ∀ f g, P f → P g → P (f * g))
  (hmul : ∀ f g, P f → P g → v (f * g) = v f * v g)

include hD hadd hPmul hmul in
theorem valueTaylorSeries_mul : ∀ f g, P f → P g → tuG v (f * g) = tuG v f * tuG v g := by
  intro f g hf hg
  ext n
  induction n generalizing f g with
  | zero => rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_valueTaylorSeries,
      constantCoeff_valueTaylorSeries, constantCoeff_valueTaylorSeries, hmul f g hf hg]
  | succ n ih =>
    apply coeff_succ_eq_of_coeff_derivative
    rw [← valueTaylorSeries_derivative, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      valueTaylorSeries_add P v hD hadd _ _ (hPmul _ _ hf (hD g hg)) (hPmul _ _ hg (hD f hf)), map_add,
      ih _ _ hf (hD g hg), ih _ _ hg (hD f hf), Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
      valueTaylorSeries_derivative, valueTaylorSeries_derivative]

end Ring

end
end AbsoluteGrothendieck.W72.TorsionTranslation

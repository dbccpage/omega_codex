import Mathlib
noncomputable section
open Classical PowerSeries
namespace PadicSections.G.LocalCurveModels

section G0V
variable {R : Type} [CommRing R] (c : R)

def LegendreContraction (f : R⟦X⟧) : R⟦X⟧ := X ^ 2 * ((1 - f) * (1 - C c * f))

def LegendreIterate : ℕ → R⟦X⟧
  | 0 => 0
  | k + 1 => LegendreContraction c (LegendreIterate k)

theorem X_pow_dvd_legendreContraction_sub {m : ℕ} {f g : R⟦X⟧} (h : X ^ m ∣ f - g) :
    X ^ (m + 2) ∣ LegendreContraction c f - LegendreContraction c g := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q * (C c * (f + g) - (1 + C c)), ?_⟩
  unfold LegendreContraction
  have e : (1 - f) * (1 - C c * f) - (1 - g) * (1 - C c * g) = (f - g) * (C c * (f + g) - (1 + C c)) := by ring
  rw [← mul_sub, e, hq]; ring

theorem X_pow_dvd_legendreIterate_sub_succ (k : ℕ) : X ^ (2 * k + 2) ∣ LegendreIterate c k - LegendreIterate c (k + 1) := by
  induction k with
  | zero => exact ⟨-1, by simp [LegendreIterate, LegendreContraction]⟩
  | succ k ih =>
    have := X_pow_dvd_legendreContraction_sub c ih
    rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by ring]
    exact this

theorem X_pow_dvd_legendreIterate_sub (i j : ℕ) (hij : i ≤ j) : X ^ (2 * i + 2) ∣ LegendreIterate c i - LegendreIterate c j := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h2 : X ^ (2 * i + 2) ∣ LegendreIterate c j - LegendreIterate c (j + 1) :=
      (pow_dvd_pow X (by omega)).trans (X_pow_dvd_legendreIterate_sub_succ c j)
    have := dvd_add ih h2
    rwa [sub_add_sub_cancel] at this

def LegendreFixedSeries : R⟦X⟧ := mk fun n => coeff n (LegendreIterate c (n + 1))

theorem X_pow_dvd_legendreFixed_sub_iterate (k : ℕ) : X ^ k ∣ LegendreFixedSeries c - LegendreIterate c k := by
  rw [X_pow_dvd_iff]
  intro n hn
  rw [map_sub, LegendreFixedSeries, coeff_mk, sub_eq_zero]
  have h := X_pow_dvd_legendreIterate_sub c (n + 1) k (by omega)
  rw [X_pow_dvd_iff] at h
  have := h n (by omega)
  rwa [map_sub, sub_eq_zero] at this

theorem legendreContraction_fixedSeries : LegendreContraction c (LegendreFixedSeries c) = LegendreFixedSeries c := by
  ext n
  have h1 := X_pow_dvd_legendreContraction_sub c (X_pow_dvd_legendreFixed_sub_iterate c (n + 1))
  have h2 := X_pow_dvd_legendreFixed_sub_iterate c (n + 2)
  have h3 : X ^ (n + 1) ∣ LegendreContraction c (LegendreFixedSeries c) - LegendreFixedSeries c := by
    have e : LegendreContraction c (LegendreFixedSeries c) - LegendreFixedSeries c =
        (LegendreContraction c (LegendreFixedSeries c) - LegendreContraction c (LegendreIterate c (n + 1))) -
          (LegendreFixedSeries c - LegendreIterate c (n + 2)) := by
      simp only [LegendreIterate]; ring
    rw [e]
    exact dvd_sub ((pow_dvd_pow X (by omega)).trans h1) ((pow_dvd_pow X (by omega)).trans h2)
  rw [X_pow_dvd_iff] at h3
  have := h3 n (by omega)
  rwa [map_sub, sub_eq_zero] at this

def IsEvenPowerSeries (f : R⟦X⟧) : Prop := ∀ n, Odd n → coeff n f = 0

theorem isEvenPowerSeries_mul {f g : R⟦X⟧} (hf : IsEvenPowerSeries f) (hg : IsEvenPowerSeries g) : IsEvenPowerSeries (f * g) := by
  intro n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rcases Nat.even_or_odd p.1 with h | h
  · have : Odd p.2 := by
      have : p.2 = n - p.1 := by omega
      rw [this]; exact Nat.Odd.sub_even (by omega) hn h
    rw [hg _ this, mul_zero]
  · rw [hf _ h, zero_mul]

theorem isEvenPowerSeries_add {f g : R⟦X⟧} (hf : IsEvenPowerSeries f) (hg : IsEvenPowerSeries g) : IsEvenPowerSeries (f + g) :=
  fun n hn => by rw [map_add, hf n hn, hg n hn, add_zero]

theorem isEvenPowerSeries_sub {f g : R⟦X⟧} (hf : IsEvenPowerSeries f) (hg : IsEvenPowerSeries g) : IsEvenPowerSeries (f - g) :=
  fun n hn => by rw [map_sub, hf n hn, hg n hn, sub_zero]

theorem isEvenPowerSeries_C (a : R) : IsEvenPowerSeries (C a) := fun n hn => by
  rw [coeff_C, if_neg (by rintro rfl; exact (Nat.not_odd_zero hn))]

theorem isEvenPowerSeries_one : IsEvenPowerSeries (1 : R⟦X⟧) := by
  have := isEvenPowerSeries_C (R := R) 1; rwa [map_one] at this

theorem isEvenPowerSeries_X_sq : IsEvenPowerSeries (X ^ 2 : R⟦X⟧) := fun n hn => by
  rw [coeff_X_pow, if_neg (by rintro rfl; exact (Nat.not_odd_iff_even.2 even_two) hn)]

theorem isEvenPowerSeries_legendreContraction {f : R⟦X⟧} (hf : IsEvenPowerSeries f) : IsEvenPowerSeries (LegendreContraction c f) :=
  isEvenPowerSeries_mul isEvenPowerSeries_X_sq (isEvenPowerSeries_mul (isEvenPowerSeries_sub isEvenPowerSeries_one hf)
    (isEvenPowerSeries_sub isEvenPowerSeries_one (isEvenPowerSeries_mul (isEvenPowerSeries_C c) hf)))

theorem isEvenPowerSeries_legendreIterate (k : ℕ) : IsEvenPowerSeries (LegendreIterate c k) := by
  induction k with
  | zero => intro n _; simp [LegendreIterate]
  | succ k ih => exact isEvenPowerSeries_legendreContraction c ih

theorem isEvenPowerSeries_legendreFixed : IsEvenPowerSeries (LegendreFixedSeries c) := fun n hn => by
  rw [LegendreFixedSeries, coeff_mk]; exact isEvenPowerSeries_legendreIterate c (n + 1) n hn

def LegendreUnitSeries : R⟦X⟧ := (1 - LegendreFixedSeries c) * (1 - C c * LegendreFixedSeries c)

theorem legendreFixed_eq_X_sq_mul_unit : LegendreFixedSeries c = X ^ 2 * LegendreUnitSeries c := by
  rw [← legendreContraction_fixedSeries c]; rfl

theorem constantCoeff_legendreUnit : constantCoeff (LegendreUnitSeries c) = 1 := by
  have hv : constantCoeff (LegendreFixedSeries c) = 0 := by
    rw [legendreFixed_eq_X_sq_mul_unit, map_mul, map_pow, constantCoeff_X]; ring
  simp only [LegendreUnitSeries, map_mul, map_sub, map_one, hv, constantCoeff_C]; ring

theorem isEvenPowerSeries_legendreUnit : IsEvenPowerSeries (LegendreUnitSeries c) :=
  isEvenPowerSeries_mul (isEvenPowerSeries_sub isEvenPowerSeries_one (isEvenPowerSeries_legendreFixed c))
    (isEvenPowerSeries_sub isEvenPowerSeries_one (isEvenPowerSeries_mul (isEvenPowerSeries_C c) (isEvenPowerSeries_legendreFixed c)))

theorem legendreUnit_equation : LegendreUnitSeries c = (1 - X ^ 2 * LegendreUnitSeries c) * (1 - C c * (X ^ 2 * LegendreUnitSeries c)) := by
  conv_lhs => rw [LegendreUnitSeries, legendreFixed_eq_X_sq_mul_unit]

end G0V
end PadicSections.G.LocalCurveModels

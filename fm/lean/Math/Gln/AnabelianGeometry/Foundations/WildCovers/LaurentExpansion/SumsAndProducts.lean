import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.PowerSeries

universe u

namespace PadicSections
namespace Y

open B Polynomial

variable {K' F : Type u} [Field K'] [Field F] [Algebra K' F]

theorem Ps3_add (Q : HPlace K' F) {t f g : F} {s s' : PowerSeries K'}
    (h : SeriesApproximatesAtPlace Q t f s) (h' : SeriesApproximatesAtPlace Q t g s') :
    SeriesApproximatesAtPlace Q t (f + g) (s + s') := by
  intro n
  obtain ⟨r, hr, e⟩ := h n
  obtain ⟨r', hr', e'⟩ := h' n
  refine ⟨r + r', (Valuation.map_add _ _ _).trans (max_le hr hr'), ?_⟩
  rw [map_add, map_add, e, e']
  ring

theorem Ps3_mem (Q : HPlace K' F) {x : F} : Q.1.valuation x ≤ 1 ↔ x ∈ Q.1 :=
  Q.1.valuation_le_one_iff x

theorem Ps3_mul (Q : HPlace K' F) {t f g : F} (ht : Q.1.valuation t ≤ 1)
    {s s' : PowerSeries K'} (h : SeriesApproximatesAtPlace Q t f s) (h' : SeriesApproximatesAtPlace Q t g s') :
    SeriesApproximatesAtPlace Q t (f * g) (s * s') := by
  intro n
  obtain ⟨r, hr, e⟩ := h n
  obtain ⟨r', hr', e'⟩ := h' n
  have hdvd : X ^ n ∣ PowerSeries.trunc n s * PowerSeries.trunc n s' -
      PowerSeries.trunc n (s * s') := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, ← PowerSeries.trunc_trunc_mul_trunc, PowerSeries.coeff_trunc, if_pos hd,
      ← Polynomial.coe_mul, Polynomial.coeff_coe, sub_self]
  obtain ⟨R, hR⟩ := hdvd
  have htr : aeval t (PowerSeries.trunc n (s * s')) = aeval t (PowerSeries.trunc n s) *
      aeval t (PowerSeries.trunc n s') - t ^ n * aeval t R := by
    have := congrArg (aeval t) hR
    simp only [map_sub, map_mul, map_pow, aeval_X] at this
    linear_combination -this
  have hm : ∀ p : K'[X], aeval t p ∈ Q.1 := fun p =>
    (Ps3_mem Q).1 (PadicSections.K.PlaceChartPoint.aeval_le Q ht p)
  have htm : t ∈ Q.1 := (Ps3_mem Q).1 ht
  have hrm : r ∈ Q.1 := (Ps3_mem Q).1 hr
  have hrm' : r' ∈ Q.1 := (Ps3_mem Q).1 hr'
  refine ⟨aeval t R + aeval t (PowerSeries.trunc n s) * r' + r * aeval t (PowerSeries.trunc n s') +
    t ^ n * r * r', (Ps3_mem Q).2 ?_, ?_⟩
  · exact add_mem (add_mem (add_mem (hm R) (mul_mem (hm _) hrm'))
      (mul_mem hrm (hm _))) (mul_mem (mul_mem (pow_mem htm n) hrm) hrm')
  · rw [htr, e, e']
    ring

theorem Ps3_const (Q : HPlace K' F) (t : F) (c : K') :
    SeriesApproximatesAtPlace Q t (algebraMap K' F c) (PowerSeries.C c) := by
  intro n
  cases n with
  | zero => exact ⟨algebraMap K' F c, PadicSections.K.PlaceChartPoint.cle Q c, by simp⟩
  | succ n => exact ⟨0, by simp, by rw [PowerSeries.trunc_C, aeval_C]; simp⟩

theorem Ps3_X (Q : HPlace K' F) {t : F} (ht : Q.1.valuation t ≤ 1) :
    SeriesApproximatesAtPlace Q t t PowerSeries.X := by
  intro n
  match n with
  | 0 => exact ⟨t, ht, by simp⟩
  | 1 =>
    refine ⟨1, by simp, ?_⟩
    have : PowerSeries.trunc 1 (PowerSeries.X : PowerSeries K') = 0 := by
      ext m
      simp only [PowerSeries.coeff_trunc, PowerSeries.coeff_X, coeff_zero]
      split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)
    rw [this]; simp
  | n + 2 => exact ⟨0, by simp, by rw [PowerSeries.trunc_X, aeval_X]; simp⟩

theorem Ps3_low (Q : HPlace K' F) {t f : F} (ht : IsUnif Q t) {s : PowerSeries K'}
    (h : SeriesApproximatesAtPlace Q t f s) (h0 : PowerSeries.coeff 0 s = 0) : Q.1.valuation f < 1 := by
  obtain ⟨r, hr, e⟩ := h 1
  have : PowerSeries.trunc 1 s = 0 := by
    ext m
    rw [PowerSeries.coeff_trunc, coeff_zero]
    split_ifs with hm
    · rw [show m = 0 by omega, h0]
    · rfl
  rw [this, map_zero, zero_add, pow_one] at e
  rw [e, map_mul]
  calc Q.1.valuation t * Q.1.valuation r ≤ Q.1.valuation t * 1 := mul_le_mul_right hr _
    _ = Q.1.valuation t := mul_one _
    _ < 1 := ht.1

theorem Ps3_reg (Q : HPlace K' F) {t f : F} {s : PowerSeries K'}
    (h : SeriesApproximatesAtPlace Q t f s) : Q.1.valuation f ≤ 1 := by
  obtain ⟨r, hr, e⟩ := h 0
  rw [e]; simpa using hr

end Y
end PadicSections

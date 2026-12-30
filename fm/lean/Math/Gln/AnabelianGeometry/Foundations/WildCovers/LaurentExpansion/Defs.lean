import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.Uniqueness
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.SumsAndProducts

universe u

namespace PadicSections
namespace Y

open B Polynomial

variable {K' F : Type u} [Field K'] [Field F] [Algebra K' F]

noncomputable def LaurentPoleOrderAtPlace (Q : HPlace K' F) (t f : F) : ℕ := by
  classical
  exact if h : ∃ N : ℕ, Q.1.valuation (t ^ N * f) ≤ 1 then Nat.find h else 0

noncomputable def LaurentExpansionAtPlace (Q : HPlace K' F) (t f : F) : LaurentSeries K' :=
  HahnSeries.single (-(LaurentPoleOrderAtPlace Q t f : ℤ)) (1 : K') *
    HahnSeries.ofPowerSeries ℤ K' (PowerSeriesExpansionAtPlace Q t (t ^ LaurentPoleOrderAtPlace Q t f * f))

theorem laurentPoleOrderAtPlace_spec (Q : HPlace K' F) {t : F}
    (hN : ∀ f : F, ∃ N : ℕ, Q.1.valuation (t ^ N * f) ≤ 1) (f : F) :
    Q.1.valuation (t ^ LaurentPoleOrderAtPlace Q t f * f) ≤ 1 := by
  classical
  unfold LaurentPoleOrderAtPlace
  rw [dif_pos (hN f)]
  convert Nat.find_spec (hN f)

theorem Lau_ser_eq (Q : HPlace K' F) {t : F} (ht : IsUnif Q t) (ht0 : t ≠ 0)
    (hres : ∀ f : F, Q.1.valuation f ≤ 1 → ∃ c : K', Q.1.valuation (f - algebraMap K' F c) < 1)
    {g : F} {s : PowerSeries K'} (h : SeriesApproximatesAtPlace Q t g s) : PowerSeriesExpansionAtPlace Q t g = s :=
  Ps2_uniq Q ht ht0 (seriesApproximatesAtPlace_powerSeriesExpansion Q ht ht0 hres (Ps3_reg Q h)) h

theorem seriesApproximatesAtPlace_pow (Q : HPlace K' F) {t : F} (ht : Q.1.valuation t ≤ 1) (k : ℕ) :
    SeriesApproximatesAtPlace Q t (t ^ k) (PowerSeries.X ^ k) := by
  induction k with
  | zero => simpa using Ps3_const Q t 1
  | succ k ih => rw [pow_succ, pow_succ]; exact Ps3_mul Q ht ih (Ps3_X Q ht)

theorem Lau_valid_add (Q : HPlace K' F) {t : F} (ht : Q.1.valuation t ≤ 1) {f : F}
    {M : ℕ} (h : Q.1.valuation (t ^ M * f) ≤ 1) (k : ℕ) :
    Q.1.valuation (t ^ (M + k) * f) ≤ 1 := by
  rw [pow_add, mul_comm (t ^ M), mul_assoc, map_mul, map_pow]
  calc Q.1.valuation t ^ k * Q.1.valuation (t ^ M * f) ≤ 1 * 1 :=
        mul_le_mul' (pow_le_one₀ zero_le ht) h
    _ = 1 := one_mul 1

theorem Lau_key (Q : HPlace K' F) {t : F} (ht : IsUnif Q t) (ht0 : t ≠ 0)
    (hres : ∀ f : F, Q.1.valuation f ≤ 1 → ∃ c : K', Q.1.valuation (f - algebraMap K' F c) < 1)
    (hN : ∀ f : F, ∃ N : ℕ, Q.1.valuation (t ^ N * f) ≤ 1) {f : F} {M : ℕ}
    (hM : Q.1.valuation (t ^ M * f) ≤ 1) :
    LaurentExpansionAtPlace Q t f = HahnSeries.single (-(M : ℤ)) (1 : K') *
      HahnSeries.ofPowerSeries ℤ K' (PowerSeriesExpansionAtPlace Q t (t ^ M * f)) := by
  have htl : Q.1.valuation t ≤ 1 := ht.1.le
  set N := LaurentPoleOrderAtPlace Q t f with hNdef
  have hNf := laurentPoleOrderAtPlace_spec Q hN f
  rw [← hNdef] at hNf
  have eA := Ps3_mul Q htl (seriesApproximatesAtPlace_pow Q htl M)
    (seriesApproximatesAtPlace_powerSeriesExpansion Q ht ht0 hres hNf)
  have eB := Ps3_mul Q htl (seriesApproximatesAtPlace_pow Q htl N)
    (seriesApproximatesAtPlace_powerSeriesExpansion Q ht ht0 hres hM)
  have hc : t ^ M * (t ^ N * f) = t ^ N * (t ^ M * f) := by ring
  rw [hc] at eA
  have e0 := (Lau_ser_eq Q ht ht0 hres eA).symm.trans (Lau_ser_eq Q ht ht0 hres eB)
  have e1 := congrArg (HahnSeries.ofPowerSeries ℤ K') e0
  rw [map_mul, map_mul, HahnSeries.ofPowerSeries_X_pow, HahnSeries.ofPowerSeries_X_pow] at e1
  unfold LaurentExpansionAtPlace
  rw [← hNdef]
  have s1 : HahnSeries.single (-(N : ℤ)) (1 : K') = HahnSeries.single (-(N : ℤ) + -(M : ℤ)) 1 *
      HahnSeries.single (M : ℤ) 1 := by rw [HahnSeries.single_mul_single]; simp
  have s2 : HahnSeries.single (-(M : ℤ)) (1 : K') = HahnSeries.single (-(N : ℤ) + -(M : ℤ)) 1 *
      HahnSeries.single (N : ℤ) 1 := by rw [HahnSeries.single_mul_single]; simp
  rw [s1, s2, mul_assoc, mul_assoc, e1]

end Y
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

variable {k : Type} [Field k]

def HasNoNegativeCoeff (A : LaurentSeries k) : Prop := ∀ n : ℤ, n < 0 → A.coeff n = 0

theorem eq_ofPowerSeries_of_hasNoNegativeCoeff {A : LaurentSeries k} (hA : HasNoNegativeCoeff A) :
    A = HahnSeries.ofPowerSeries ℤ k (PowerSeries.mk fun n => A.coeff n) := by
  ext n
  rw [PowerSeries.coeff_coe]
  split_ifs with h
  · exact hA n h
  · rw [PowerSeries.coeff_mk]
    congr 1
    omega

theorem hasNoNegativeCoeff_mul {A B : LaurentSeries k} (hA : HasNoNegativeCoeff A) (hB : HasNoNegativeCoeff B) :
    HasNoNegativeCoeff (A * B) := by
  intro n hn
  rw [eq_ofPowerSeries_of_hasNoNegativeCoeff hA, eq_ofPowerSeries_of_hasNoNegativeCoeff hB, ← map_mul, PowerSeries.coeff_coe, if_pos hn]

theorem coeff_zero_mul_of_hasNoNegativeCoeff {A B : LaurentSeries k} (hA : HasNoNegativeCoeff A) (hB : HasNoNegativeCoeff B) :
    (A * B).coeff 0 = A.coeff 0 * B.coeff 0 := by
  conv_lhs => rw [eq_ofPowerSeries_of_hasNoNegativeCoeff hA, eq_ofPowerSeries_of_hasNoNegativeCoeff hB, ← map_mul, PowerSeries.coeff_coe, if_neg (by omega)]
  simp

theorem laurent_coeff_X_mul_succ (A : LaurentSeries k) (n : ℤ) : (LaurentSeriesX * A).coeff (n + 1) = A.coeff n := by
  unfold LaurentSeriesX
  simp [HahnSeries.coeff_single_mul]

theorem laurentResidueMulDeriv_X (A : LaurentSeries k) : LaurentResidueMulDeriv A LaurentSeriesX = A.coeff (-1) := by
  unfold LaurentResidueMulDeriv LaurentSeriesX
  rw [finsum_eq_single _ (1 : ℤ)]
  · simp
  · intro m hm
    simp [hm]

theorem laurentResidueMulDeriv_single (G : LaurentSeries k) (n : ℤ) :
    LaurentResidueMulDeriv (HahnSeries.single (-n) (1 : k)) G = (n : k) * G.coeff n := by
  unfold LaurentResidueMulDeriv
  rw [finsum_eq_single _ n]
  · simp
  · intro m hm
    have : -m ≠ -n := by omega
    simp [this]

theorem laurent_X_zpow_eq_single (z : ℤ) : (LaurentSeriesX : LaurentSeries k) ^ z = HahnSeries.single z 1 := by
  unfold LaurentSeriesX
  rcases z with m | m
  · simp [HahnSeries.single_pow]
  · rw [zpow_negSucc, HahnSeries.single_pow, one_pow]
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single, one_mul]
    simp [Int.negSucc_eq]

end G
end PadicSections

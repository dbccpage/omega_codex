import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RootInDisc.Part02
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RootInDisc.FixedPoint
noncomputable section
open Classical Filter PowerSeries
namespace PadicSections.G.LocalCurveModels

section E
variable {S : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S]

def LinearQuotientCoeff₂ (a : ℕ → S) (w : S) (n : ℕ) : S := ∑' k, a (n + 1 + k) * w ^ k

theorem summable_shifted_coeff_mul_pow {a : ℕ → S} (ha : ∀ n, ‖a n‖ ≤ 1) {w : S} (hw : ‖w‖ < 1) (n : ℕ) :
    Summable fun k => a (n + 1 + k) * w ^ k :=
  summable_of_norm_le_norm_pow hw _ fun k => by
    rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (ha _)

theorem linearQuotientCoeff_eq_add_mul_succ₂ {a : ℕ → S} (ha : ∀ n, ‖a n‖ ≤ 1) {w : S} (hw : ‖w‖ < 1) (n : ℕ) :
    LinearQuotientCoeff₂ a w n = a (n + 1) + w * LinearQuotientCoeff₂ a w (n + 1) := by
  unfold LinearQuotientCoeff₂
  rw [(summable_shifted_coeff_mul_pow ha hw n).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [add_zero, pow_zero, mul_one]
  congr 1
  refine tsum_congr fun k => ?_
  rw [show n + 1 + (k + 1) = n + 1 + 1 + k by omega, pow_succ]; ring

theorem const_coeff_eq_neg_mul_linearQuotientCoeff {a : ℕ → S} {w : S} (hs : HasSum (fun n => a n * w ^ n) 0) :
    a 0 = -(w * LinearQuotientCoeff₂ a w 0) := by
  have e := hs.tsum_eq
  rw [hs.summable.tsum_eq_zero_add] at e
  have e2 : ∑' k, a (k + 1) * w ^ (k + 1) = w * LinearQuotientCoeff₂ a w 0 := by
    unfold LinearQuotientCoeff₂
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [show 0 + 1 + k = k + 1 by omega, pow_succ]; ring
  rw [e2, pow_zero, mul_one] at e
  linear_combination e

theorem norm_linearQuotientCoeff_le_one {a : ℕ → S} (ha : ∀ n, ‖a n‖ ≤ 1) {w : S} (hw : ‖w‖ < 1) (n : ℕ) :
    ‖LinearQuotientCoeff₂ a w n‖ ≤ 1 :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun k => by
    rw [norm_mul, norm_pow]; exact mul_le_one₀ (ha _) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hw.le)

theorem mk_eq_X_sub_C_mul_linearQuotient₂ {a : ℕ → S} (ha : ∀ n, ‖a n‖ ≤ 1) {w : S} (hw : ‖w‖ < 1)
    (hs : HasSum (fun n => a n * w ^ n) 0) : mk a = (X - C w) * mk (LinearQuotientCoeff₂ a w) := by
  refine PowerSeries.ext fun n => ?_
  cases n with
  | zero =>
    rw [sub_mul, map_sub, coeff_zero_X_mul, coeff_C_mul, coeff_mk, coeff_mk, const_coeff_eq_neg_mul_linearQuotientCoeff hs]; ring
  | succ n =>
    rw [sub_mul, map_sub, coeff_succ_X_mul, coeff_C_mul, coeff_mk, coeff_mk, coeff_mk, linearQuotientCoeff_eq_add_mul_succ₂ ha hw n]
    ring

end E

theorem weierstrassPreparationDegreeOne_holds : WeierstrassPreparationDegreeOne := by
  intro S K _ _ L f hf hn h0 h1
  have := L.ul.1
  have := L.ul.2.1
  have ha : ∀ n : ℕ, ‖(fun n : ℕ => L.co f 0 (n : ℤ)) n‖ ≤ 1 := fun n => (L.nr f 1 zero_le_one).1 hn 0 _
  have h0' : ‖(fun n : ℕ => L.co f 0 (n : ℤ)) 0‖ < 1 := by simpa using h0
  have h1' : ‖(fun n : ℕ => L.co f 0 (n : ℤ)) 1‖ = 1 := by simpa using h1
  obtain ⟨w, hw, hwe⟩ := exists_fixedPoint_rootContraction _ ha h0' h1'
  have hs := hasSum_zero_of_rootContraction_fixed _ ha h0' h1' w hw hwe
  have hw1 : ‖w‖ < 1 := hw.trans_lt h0'
  have hbd : HasBoundedCoeffs (mk (LinearQuotientCoeff₂ (fun n : ℕ => L.co f 0 (n : ℤ)) w)) :=
    ⟨1, fun n => by rw [coeff_mk]; exact norm_linearQuotientCoeff_le_one ha hw1 n⟩
  refine ⟨w, LaurentOfPowerSeries L (mk (LinearQuotientCoeff₂ (fun n : ℕ => L.co f 0 (n : ℤ)) w)), by simpa using hw,
    hasNoPolarPart_laurentOfPowerSeries L _ hbd, norm_laurentOfPowerSeries_le L _ hbd zero_le_one (fun n => by rw [coeff_mk]; exact norm_linearQuotientCoeff_le_one ha hw1 n), ?_⟩
  conv_lhs => rw [← laurentOfPowerSeries_powerSeriesOfLaurent L hf]
  have hps : PowerSeriesOfLaurent L f = mk fun n : ℕ => L.co f 0 (n : ℤ) := rfl
  have hXw : HasBoundedCoeffs ((X : PowerSeries S) - C w) := hasBoundedCoeffs_sub hasBoundedCoeffs_X (hasBoundedCoeffs_C w)
  rw [hps, mk_eq_X_sub_C_mul_linearQuotient₂ ha hw1 hs, laurentOfPowerSeries_mul L hXw hbd,
    laurentOfPowerSeries_sub L hasBoundedCoeffs_X (hasBoundedCoeffs_C w), laurentOfPowerSeries_X, laurentOfPowerSeries_C]

end PadicSections.G.LocalCurveModels

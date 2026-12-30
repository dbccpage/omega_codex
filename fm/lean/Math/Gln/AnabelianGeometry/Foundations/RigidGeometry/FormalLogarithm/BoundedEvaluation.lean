import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FormalLogarithm.Part06
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
section
variable {l : ℕ} [Fact l.Prime]

def IsUnitBounded (F : PowerSeries ℂ_[l]) : Prop := ∀ n, ‖PowerSeries.coeff n F‖ ≤ 1

def PowerSeriesValue₂ (F : PowerSeries ℂ_[l]) (z : ℂ_[l]) : ℂ_[l] := ∑' n, PowerSeries.coeff n F * z ^ n

theorem summable_norm_of_isUnitBounded {F : PowerSeries ℂ_[l]} (hF : IsUnitBounded F) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    Summable fun n => ‖PowerSeries.coeff n F * z ^ n‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hF n))
    (summable_geometric_of_lt_one (norm_nonneg _) hz)

theorem hasSum_powerSeriesValue {F : PowerSeries ℂ_[l]} (hF : IsUnitBounded F) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    HasSum (fun n => PowerSeries.coeff n F * z ^ n) (PowerSeriesValue₂ F z) := (summable_norm_of_isUnitBounded hF hz).of_norm.hasSum

theorem isUnitBounded_mul {F G : PowerSeries ℂ_[l]} (hF : IsUnitBounded F) (hG : IsUnitBounded G) : IsUnitBounded (F * G) :=
  fun n => by
    rw [PowerSeries.coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p _ =>
      (norm_mul_le _ _).trans (mul_le_one₀ (hF _) (norm_nonneg _) (hG _))

theorem isUnitBounded_pow {F : PowerSeries ℂ_[l]} (hF : IsUnitBounded F) (m : ℕ) : IsUnitBounded (F ^ m) := by
  induction m with
  | zero => intro n; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp
  | succ m ih => rw [pow_succ]; exact isUnitBounded_mul ih hF

theorem isUnitBounded_sub {F G : PowerSeries ℂ_[l]} (hF : IsUnitBounded F) (hG : IsUnitBounded G) : IsUnitBounded (F - G) :=
  fun n => by
    rw [map_sub, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hF n) (by rw [norm_neg]; exact hG n))

theorem isUnitBounded_add {F G : PowerSeries ℂ_[l]} (hF : IsUnitBounded F) (hG : IsUnitBounded G) : IsUnitBounded (F + G) :=
  fun n => by
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hF n) (hG n))

theorem isUnitBounded_C {c : ℂ_[l]} (hc : ‖c‖ ≤ 1) : IsUnitBounded (PowerSeries.C c) := fun n => by
  rw [PowerSeries.coeff_C]; split_ifs
  · exact hc
  · simp

theorem isUnitBounded_inv {F : PowerSeries ℂ_[l]} (hF : IsUnitBounded F) (h0 : ‖(PowerSeries.constantCoeff F)⁻¹‖ ≤ 1) :
    IsUnitBounded F⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [PowerSeries.coeff_inv]
    split_ifs with hn
    · exact h0
    · rw [norm_mul, norm_neg]
      refine mul_le_one₀ h0 (norm_nonneg _) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p _ => ?_)
      split_ifs with hp
      · exact (norm_mul_le _ _).trans (mul_le_one₀ (hF _) (norm_nonneg _) (ih _ hp))
      · simp

theorem powerSeriesValue_mul {F G : PowerSeries ℂ_[l]} (hF : IsUnitBounded F) (hG : IsUnitBounded G) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    PowerSeriesValue₂ (F * G) z = PowerSeriesValue₂ F z * PowerSeriesValue₂ G z := by
  unfold PowerSeriesValue₂
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_of_isUnitBounded hF hz) (summable_norm_of_isUnitBounded hG hz)]
  congr 1; funext n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]; ring

theorem powerSeriesValue_pow {F : PowerSeries ℂ_[l]} (hF : IsUnitBounded F) {z : ℂ_[l]} (hz : ‖z‖ < 1) (m : ℕ) :
    PowerSeriesValue₂ (F ^ m) z = PowerSeriesValue₂ F z ^ m := by
  induction m with
  | zero =>
    unfold PowerSeriesValue₂
    rw [pow_zero, pow_zero, tsum_eq_single 0 (fun n hn => by rw [PowerSeries.coeff_one, if_neg hn, zero_mul])]
    simp
  | succ m ih => rw [pow_succ, powerSeriesValue_mul (isUnitBounded_pow hF m) hF hz, ih, pow_succ]

theorem powerSeriesValue_C (c z : ℂ_[l]) : PowerSeriesValue₂ (PowerSeries.C c) z = c := by
  unfold PowerSeriesValue₂
  rw [tsum_eq_single 0 (fun n hn => by rw [PowerSeries.coeff_C, if_neg hn, zero_mul])]
  simp

theorem powerSeriesValue_sub {F G : PowerSeries ℂ_[l]} (hF : IsUnitBounded F) (hG : IsUnitBounded G) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    PowerSeriesValue₂ (F - G) z = PowerSeriesValue₂ F z - PowerSeriesValue₂ G z := by
  unfold PowerSeriesValue₂
  rw [show (fun n => PowerSeries.coeff n (F - G) * z ^ n) = fun n => PowerSeries.coeff n F * z ^ n - PowerSeries.coeff n G * z ^ n
    from funext fun n => by rw [map_sub, sub_mul]]
  exact ((hasSum_powerSeriesValue hF hz).sub (hasSum_powerSeriesValue hG hz)).tsum_eq

theorem powerSeriesValue_add {F G : PowerSeries ℂ_[l]} (hF : IsUnitBounded F) (hG : IsUnitBounded G) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    PowerSeriesValue₂ (F + G) z = PowerSeriesValue₂ F z + PowerSeriesValue₂ G z := by
  unfold PowerSeriesValue₂
  rw [show (fun n => PowerSeries.coeff n (F + G) * z ^ n) = fun n => PowerSeries.coeff n F * z ^ n + PowerSeries.coeff n G * z ^ n
    from funext fun n => by rw [map_add, add_mul]]
  exact ((hasSum_powerSeriesValue hF hz).add (hasSum_powerSeriesValue hG hz)).tsum_eq

theorem norm_powerSeriesValue_le {F : PowerSeries ℂ_[l]} (hF : IsUnitBounded F) (h0 : PowerSeries.constantCoeff F = 0)
    {z : ℂ_[l]} (hz : ‖z‖ < 1) : ‖PowerSeriesValue₂ F z‖ ≤ ‖z‖ := by
  unfold PowerSeriesValue₂
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg z) fun n => ?_
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, zero_mul, norm_zero]; exact norm_nonneg z
  · rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hF n)).trans
      (pow_le_of_le_one (norm_nonneg z) hz.le (Nat.pos_iff_ne_zero.mp hn))
end
end PadicSections.G.LocalCurveModels

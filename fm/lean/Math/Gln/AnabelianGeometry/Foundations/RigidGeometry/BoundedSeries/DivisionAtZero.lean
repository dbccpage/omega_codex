import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.BoundedSeries.InfiniteDivisibility
import Gln.AnabelianGeometry.Foundations.RigidGeometry.BoundedSeries.Summability
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalExpansion.LaurentShift
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
namespace BoundedSeriesCancellation
variable {B : Type} [NormedField B] [IsUltrametricDist B] [CompleteSpace B] {z : B} (hz : ‖z‖ < 1)
include hz

def ev (z : B) (f : PowerSeries B) : B := ∑' n, PowerSeries.coeff n f * z ^ n

theorem summable_coeff_mul_pow₃ {f : PowerSeries B} (hf : Bd f) : Summable fun n => PowerSeries.coeff n f * z ^ n := by
  obtain ⟨C, hC⟩ := hf; exact summable_mul_pow_of_bounded hC hz

theorem summable_norm_coeff_mul_pow₅ {f : PowerSeries B} (hf : Bd f) : Summable fun n => ‖PowerSeries.coeff n f * z ^ n‖ := by
  obtain ⟨C, hC⟩ := hf
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left C)
  rw [norm_mul, norm_pow]; exact mul_le_mul_of_nonneg_right (hC n) (pow_nonneg (norm_nonneg _) _)

theorem ev_add {f g : PowerSeries B} (hf : Bd f) (hg : Bd g) : ev z (f + g) = ev z f + ev z g := by
  simp only [ev, map_add, add_mul]; exact (summable_coeff_mul_pow₃ hz hf).tsum_add (summable_coeff_mul_pow₃ hz hg)

theorem ev_mul {f g : PowerSeries B} (hf : Bd f) (hg : Bd g) : ev z (f * g) = ev z f * ev z g := by
  simp only [ev]
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_coeff_mul_pow₅ hz hf) (summable_norm_coeff_mul_pow₅ hz hg)]
  congr 1; funext n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]; ring

theorem ev_lin : ev z (lin z) = 0 := by
  have h : ∀ n, PowerSeries.coeff n (lin z) * z ^ n = if n = 0 then -z else if n = 1 then z else 0 := by
    intro n
    have := coeff_lin_mul z 1 n
    rw [mul_one] at this
    rw [this, PowerSeries.coeff_one]
    rcases n with _ | _ | n <;> simp
  simp only [ev, h]
  rw [tsum_eq_sum (s := {0, 1}) (fun n hn => by simp at hn; simp [hn.1, hn.2])]
  simp

theorem div_lin {f : PowerSeries B} {C : ℝ} (hC : ∀ n, ‖PowerSeries.coeff n f‖ ≤ C) (h0 : ev z f = 0) :
    ∃ q : PowerSeries B, (∀ n, ‖PowerSeries.coeff n q‖ ≤ C) ∧ f = lin z * q := by
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  have hs : ∀ n, Summable fun m => PowerSeries.coeff (n + m) f * z ^ m := fun n => summable_mul_pow_of_bounded (fun m => hC (n + m)) hz
  let q : PowerSeries B := PowerSeries.mk fun n => ∑' m, PowerSeries.coeff (n + 1 + m) f * z ^ m
  have hq : ∀ n, PowerSeries.coeff n q = ∑' m, PowerSeries.coeff (n + 1 + m) f * z ^ m := fun n => by simp [q]
  refine ⟨q, fun n => ?_, ?_⟩
  · rw [hq]
    refine LaurentSeriesCauchyProduct.hs_le (hs (n + 1)).hasSum hC0 fun m => ?_
    rw [norm_mul, norm_pow]
    exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz.le)) (hC _)
  · ext n
    rw [coeff_lin_mul, hq]
    have hsplit : ∀ k, ∑' m, PowerSeries.coeff (k + m) f * z ^ m = PowerSeries.coeff k f + z * ∑' m, PowerSeries.coeff (k + 1 + m) f * z ^ m := by
      intro k
      rw [(hs k).tsum_eq_zero_add, ← tsum_mul_left]
      simp only [add_zero, pow_zero, mul_one]
      congr 1
      refine tsum_congr fun m => ?_
      rw [show k + (m + 1) = k + 1 + m by ring, pow_succ]; ring
    rcases n with _ | n
    · rw [if_pos rfl, hq]
      have h1 := hsplit 0
      simp only [zero_add] at h1 ⊢
      have h2 : ∑' m, PowerSeries.coeff m f * z ^ m = 0 := h0
      rw [h2] at h1
      linear_combination -h1
    · rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel, hq]
      have h1 := hsplit (n + 1)
      linear_combination -h1
end BoundedSeriesCancellation
end PadicSections.G.LocalCurveModels

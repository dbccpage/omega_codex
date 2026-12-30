import Mathlib
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
namespace BoundedSeriesCancellation
variable {B : Type} [NormedField B]

def Bd (f : PowerSeries B) : Prop := ∃ C : ℝ, ∀ n, ‖PowerSeries.coeff n f‖ ≤ C

def lin (z : B) : PowerSeries B := PowerSeries.X - algebraMap B (PowerSeries B) z

theorem coeff_lin_mul (z : B) (h : PowerSeries B) (n : ℕ) :
    PowerSeries.coeff n (lin z * h) = (if n = 0 then 0 else PowerSeries.coeff (n - 1) h) - z * PowerSeries.coeff n h := by
  simp only [lin, sub_mul, map_sub]
  rw [show algebraMap B (PowerSeries B) z * h = z • h by rw [Algebra.smul_def], PowerSeries.coeff_smul, smul_eq_mul]
  congr 1
  rcases n with _ | n
  · simp
  · simp [PowerSeries.coeff_succ_X_mul]

variable [IsUltrametricDist B]

theorem usub (a c : B) : ‖a - c‖ ≤ max ‖a‖ ‖c‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-c)

theorem coeff_lin_pow_le (z : B) (hz : ‖z‖ ≤ 1) (g : PowerSeries B) (C : ℝ) (hC : ∀ m, ‖PowerSeries.coeff m g‖ ≤ C) :
    ∀ n d, ‖PowerSeries.coeff d (lin z ^ n * g)‖ ≤ C * ‖z‖ ^ (n - d) := by
  intro n
  induction n with
  | zero => intro d; simpa using hC d
  | succ n ih =>
    intro d
    rw [pow_succ, mul_comm (lin z ^ n) (lin z), mul_assoc, coeff_lin_mul]
    have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
    refine le_trans (usub _ _) (max_le ?_ ?_)
    · split_ifs with hd
      · simp; exact mul_nonneg hC0 (pow_nonneg hz0 _)
      · refine le_trans (ih (d - 1)) (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz0 hz (by omega)) hC0)
    · rw [norm_mul]
      calc ‖z‖ * ‖PowerSeries.coeff d (lin z ^ n * g)‖ ≤ ‖z‖ * (C * ‖z‖ ^ (n - d)) :=
            mul_le_mul_of_nonneg_left (ih d) hz0
        _ = C * ‖z‖ ^ (n - d + 1) := by ring
        _ ≤ C * ‖z‖ ^ (n + 1 - d) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hz0 hz (by omega)) hC0

theorem Bd_add {f g : PowerSeries B} (hf : Bd f) (hg : Bd g) : Bd (f + g) := by
  obtain ⟨C1, h1⟩ := hf; obtain ⟨C2, h2⟩ := hg
  exact ⟨C1 + C2, fun n => by rw [map_add]; exact norm_add_le_of_le (h1 n) (h2 n)⟩

theorem Bd_smul (c : B) {f : PowerSeries B} (hf : Bd f) : Bd (c • f) := by
  obtain ⟨C1, h1⟩ := hf
  exact ⟨‖c‖ * C1, fun n => by rw [PowerSeries.coeff_smul, smul_eq_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (h1 n) (norm_nonneg _)⟩

theorem Bd_mul {f g : PowerSeries B} (hf : Bd f) (hg : Bd g) : Bd (f * g) := by
  obtain ⟨C1, h1⟩ := hf; obtain ⟨C2, h2⟩ := hg
  have hC1 : 0 ≤ C1 := le_trans (norm_nonneg _) (h1 0)
  have hC2 : 0 ≤ C2 := le_trans (norm_nonneg _) (h2 0)
  refine ⟨C1 * C2, fun n => ?_⟩
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hC1 hC2) fun p _ => ?_
  rw [norm_mul]; exact mul_le_mul (h1 _) (h2 _) (norm_nonneg _) hC1

theorem Bd_lin (z : B) : Bd (lin z) := by
  refine ⟨1 + ‖z‖, fun n => ?_⟩
  have h := coeff_lin_mul z 1 n
  rw [mul_one] at h
  rw [h]
  refine le_trans (norm_sub_le _ _) (add_le_add ?_ ?_)
  · split_ifs
    · simp
    · rw [PowerSeries.coeff_one]; split_ifs <;> simp
  · rw [norm_mul, PowerSeries.coeff_one]; split_ifs <;> simp

theorem Bd_pow {f : PowerSeries B} (hf : Bd f) (n : ℕ) : Bd (f ^ n) := by
  induction n with
  | zero => exact ⟨1, fun m => by rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp⟩
  | succ n ih => rw [pow_succ]; exact Bd_mul ih hf

def DivisibleByLinearPower (z : B) (n : ℕ) (f : PowerSeries B) : Prop := ∃ g, Bd g ∧ f = lin z ^ n * g

theorem eq_zero_of_forall_linear_pow_dvd (z : B) (hz : ‖z‖ < 1) {f : PowerSeries B}
    (h : ∀ n, ∃ g : PowerSeries B, ∃ C : ℝ, (∀ m, ‖PowerSeries.coeff m g‖ ≤ C) ∧ f = lin z ^ n * g) (C0 : ℝ)
    (hC0 : ∀ n, ∀ g : PowerSeries B, ∀ C : ℝ, (∀ m, ‖PowerSeries.coeff m g‖ ≤ C) → f = lin z ^ n * g → ∀ m, ‖PowerSeries.coeff m g‖ ≤ C0) :
    f = 0 := by
  ext d
  simp only [map_zero]
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
  have hC00 : 0 ≤ C0 := by
    obtain ⟨g, C, hC, hf⟩ := h 0
    exact le_trans (norm_nonneg _) (hC0 0 g C hC hf 0)
  have hle : ∀ n, ‖PowerSeries.coeff d f‖ ≤ C0 * ‖z‖ ^ (n - d) := by
    intro n
    obtain ⟨g, C, hC, hf⟩ := h n
    rw [hf]
    exact coeff_lin_pow_le z hz.le g C0 (hC0 n g C hC hf) n d
  have ht : Tendsto (fun n : ℕ => C0 * ‖z‖ ^ (n - d)) atTop (nhds 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hz0 hz).comp (tendsto_sub_atTop_nat d)
    simpa using h1.const_mul C0
  have : ‖PowerSeries.coeff d f‖ ≤ 0 := ge_of_tendsto' ht hle
  exact norm_le_zero_iff.1 this
end BoundedSeriesCancellation
end PadicSections.G.LocalCurveModels

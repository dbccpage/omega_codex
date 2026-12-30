import Mathlib
noncomputable section
namespace PadicSections.G.LocalCurveModels

theorem tsum_coeff_add_eq_coeff_add_mul {B : Type} [NormedField B] (g : PowerSeries B) (z : B) (N : ℕ)
    (hs : Summable fun m : ℕ => PowerSeries.coeff (N + m) g * z ^ m) :
    ∑' m : ℕ, PowerSeries.coeff (N + m) g * z ^ m = PowerSeries.coeff N g + z * ∑' m : ℕ, PowerSeries.coeff (N + 1 + m) g * z ^ m := by
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [add_zero, pow_zero, mul_one]
  congr 1
  refine tsum_congr fun m => ?_
  rw [show N + (m + 1) = N + 1 + m by omega, pow_succ]
  ring

theorem exists_bounded_eq_X_sub_mul_add {B : Type} [NormedField B] [CompleteSpace B] (g : PowerSeries B) {C : ℝ}
    (hg : ∀ n, ‖PowerSeries.coeff n g‖ ≤ C) {z : B} (hz : ‖z‖ < 1) :
    ∃ (q : PowerSeries B) (c : B), (∃ C' : ℝ, ∀ n, ‖PowerSeries.coeff n q‖ ≤ C') ∧
      g = (PowerSeries.X - algebraMap B (PowerSeries B) z) * q + algebraMap B (PowerSeries B) c := by
  have hgeo := hasSum_geometric_of_lt_one (norm_nonneg z) hz
  have hb : ∀ N m, ‖PowerSeries.coeff (N + m) g * z ^ m‖ ≤ C * ‖z‖ ^ m := fun N m => by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hg _) (pow_nonneg (norm_nonneg _) _)
  have hs : ∀ N : ℕ, Summable fun m : ℕ => PowerSeries.coeff (N + m) g * z ^ m := fun N =>
    Summable.of_norm_bounded (hgeo.mul_left C).summable (hb N)
  refine ⟨PowerSeries.mk fun n => ∑' m : ℕ, PowerSeries.coeff (n + 1 + m) g * z ^ m,
    ∑' m : ℕ, PowerSeries.coeff (0 + m) g * z ^ m, ⟨C * (1 - ‖z‖)⁻¹, fun n => ?_⟩, ?_⟩
  · rw [PowerSeries.coeff_mk]
    exact tsum_of_norm_bounded (hgeo.mul_left C) (hb (n + 1))
  · ext n
    rcases n with _ | n
    · have e := tsum_coeff_add_eq_coeff_add_mul g z 0 (hs 0)
      simp only [map_add, sub_mul, map_sub, PowerSeries.coeff_zero_X_mul, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, map_smul, PowerSeries.coeff_mk, PowerSeries.coeff_one, smul_eq_mul, if_true]
      simp only [zero_add] at e ⊢
      linear_combination -e
    · have e := tsum_coeff_add_eq_coeff_add_mul g z (n + 1) (hs (n + 1))
      simp only [map_add, sub_mul, map_sub, PowerSeries.coeff_succ_X_mul, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, map_smul, PowerSeries.coeff_mk, PowerSeries.coeff_one, smul_eq_mul]
      simp only [zero_add, Nat.succ_ne_zero, if_false, mul_zero, add_zero] at e ⊢
      linear_combination -e

theorem norm_coeff_mul_le_mul₃ {B : Type} [NormedField B] [IsUltrametricDist B] (φ ψ : PowerSeries B) {C C' : ℝ}
    (hφ : ∀ n, ‖PowerSeries.coeff n φ‖ ≤ C) (hψ : ∀ n, ‖PowerSeries.coeff n ψ‖ ≤ C') :
    ∀ n, ‖PowerSeries.coeff n (φ * ψ)‖ ≤ C * C' := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hφ 0)
  have hC' : 0 ≤ C' := (norm_nonneg _).trans (hψ 0)
  intro n
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hC hC') fun p _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hφ _) (hψ _) (norm_nonneg _) hC
end PadicSections.G.LocalCurveModels

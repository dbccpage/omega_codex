import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesFactorization.NearbyRoot
import Gln.AnabelianGeometry.Foundations.RigidGeometry.ChordDivisor.Statement
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.LocalCurveModels

section W3
variable {S : Type} [NormedField S] [IsUltrametricDist S]

def SeriesTruncation (g : ℕ → S) (N : ℕ) : S[X] := ∑ n ∈ Finset.range (N + 1), C (g n) * X ^ n

theorem coeff_seriesTruncation (g : ℕ → S) (N n : ℕ) : (SeriesTruncation g N).coeff n = if n ≤ N then g n else 0 := by
  unfold SeriesTruncation
  rw [finset_sum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range, Nat.lt_succ_iff]

theorem eval_seriesTruncation (g : ℕ → S) (N : ℕ) (z : S) : (SeriesTruncation g N).eval z = ∑ n ∈ Finset.range (N + 1), g n * z ^ n := by
  unfold SeriesTruncation; rw [eval_finset_sum]; simp

theorem norm_coeff_seriesTruncation_le_one (g : ℕ → S) (hg : ∀ n, ‖g n‖ ≤ 1) (N n : ℕ) : ‖(SeriesTruncation g N).coeff n‖ ≤ 1 := by
  rw [coeff_seriesTruncation]; split_ifs
  · exact hg n
  · simp

theorem norm_eval_seriesTruncation_sub_le_pow (g : ℕ → S) (hg : ∀ n, ‖g n‖ ≤ 1) {z : S} {θ : ℝ} (hz : ‖z‖ ≤ θ) (hθ : θ ≤ 1) (N N' : ℕ)
    (hN : N ≤ N') : ‖(SeriesTruncation g N').eval z - (SeriesTruncation g N).eval z‖ ≤ θ ^ (N + 1) := by
  rw [eval_seriesTruncation, eval_seriesTruncation, ← Finset.sum_range_add_sum_Ico _ (by omega : N + 1 ≤ N' + 1), add_sub_cancel_left]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg ((norm_nonneg _).trans hz) _) fun n hn => ?_
  rw [Finset.mem_Ico] at hn
  rw [norm_mul, norm_pow]
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hz
  calc ‖g n‖ * ‖z‖ ^ n ≤ 1 * θ ^ n := by gcongr; exact hg n
    _ ≤ θ ^ (N + 1) := by rw [one_mul]; exact pow_le_pow_of_le_one hθ0 hθ hn.1

theorem seriesTruncation_eval_lipschitz (g : ℕ → S) (hg : ∀ n, ‖g n‖ ≤ 1) {z w : S} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (N : ℕ) :
    ‖(SeriesTruncation g N).eval z - (SeriesTruncation g N).eval w‖ ≤ ‖z - w‖ := by
  rw [eval_seriesTruncation, eval_seriesTruncation, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun n _ => ?_
  rw [← mul_sub, norm_mul, ← Commute.geom_sum₂_mul (Commute.all z w), norm_mul]
  have hs : ‖∑ i ∈ Finset.range n, z ^ i * w ^ (n - 1 - i)‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
      rw [norm_mul, norm_pow, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hz) (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) hw)
  calc ‖g n‖ * (‖∑ i ∈ Finset.range n, z ^ i * w ^ (n - 1 - i)‖ * ‖z - w‖) ≤ 1 * (1 * ‖z - w‖) := by
        gcongr
        · exact hg n
    _ = ‖z - w‖ := by ring
end W3
end PadicSections.G.LocalCurveModels

import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LocalExpansion.LaurentShift
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
namespace LaurentSeriesCauchyProduct
variable {S K : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K] (L : Lr 0 S K)
theorem convolution_linearFactor (w : S) (f : ℕ → S) (n : ℕ) : cv (lin w) f n = -w * f n + (if n = 0 then 0 else f (n - 1)) := by
  rcases n with _ | m
  · simp [cv, lin]
  · rw [cv, Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : ∀ i ∈ Finset.range m, lin w (i + 1 + 1) * f (m + 1 - (i + 1 + 1)) = 0 := by
      intro i _
      simp [lin]
    rw [Finset.sum_eq_zero h0]
    simp [lin]
    ring
theorem ev_lin {w : S} (hw : ‖w‖ < 1) (f : ℕ → S) (hf : ∃ B : ℝ, ∀ n, ‖f n‖ ≤ B) :
    HasSum (fun n => cv (lin w) f n * w ^ n) 0 := by
  obtain ⟨B, hB⟩ := hf
  have ht : Tendsto (fun n => f n * w ^ n) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]
    have h1 : Tendsto (fun n => w ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hw
    rw [tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
    have h2 : Tendsto (fun n => max B 0 * ‖w ^ n‖) atTop (𝓝 0) := by simpa using h1.const_mul (max B 0)
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h2
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hB n).trans (le_max_left _ _)) (norm_nonneg _)
  have hs : Summable (fun n => f n * w ^ n) := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ht
  have h1 := hs.hasSum.mul_left (-w)
  have h2 : HasSum (fun n => f n * w ^ n * w) (tsum (fun n => f n * w ^ n) * w) := hs.hasSum.mul_right w
  have h3 : HasSum (fun n => if n = 0 then 0 else f (n - 1) * w ^ n) (tsum (fun n => f n * w ^ n) * w) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, if_true, sub_zero, Nat.add_one_ne_zero, if_false,
      Nat.add_sub_cancel, pow_succ]
    simpa [mul_assoc] using h2
  have h4 := h1.add h3
  have e : -w * tsum (fun n => f n * w ^ n) + tsum (fun n => f n * w ^ n) * w = 0 := by ring
  rw [e] at h4
  have e2 : (fun n => cv (lin w) f n * w ^ n) = (fun b => -w * (f b * w ^ b) + if b = 0 then 0 else f (b - 1) * w ^ b) := by
    funext n
    rw [convolution_linearFactor]
    split_ifs <;> ring
  rw [e2]
  exact h4
end LaurentSeriesCauchyProduct
end PadicSections.G.LocalCurveModels

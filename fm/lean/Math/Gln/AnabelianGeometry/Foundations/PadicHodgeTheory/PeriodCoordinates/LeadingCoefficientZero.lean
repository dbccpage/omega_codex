import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.FormalLogarithm.DiscRestriction
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem pow_add_two_mul_le_two_mul_sq (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) (n : ℕ) : t ^ (n + 2) * ((n + 2 : ℕ) : ℝ) ≤ 2 * t ^ 2 := by
  have h1 : ((n + 2 : ℕ) : ℝ) ≤ 2 * 2 ^ n := by
    have : n + 2 ≤ 2 * 2 ^ n := by
      induction n with
      | zero => norm_num
      | succ n ih => rw [pow_succ]; omega
    exact_mod_cast this
  have h2 : t ^ n * 2 ^ n ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) (by linarith)
  calc t ^ (n + 2) * ((n + 2 : ℕ) : ℝ) ≤ t ^ (n + 2) * (2 * 2 ^ n) := by gcongr
    _ = 2 * t ^ 2 * (t ^ n * 2 ^ n) := by ring
    _ ≤ 2 * t ^ 2 * 1 := by gcongr
    _ = 2 * t ^ 2 := mul_one _

theorem leading_coeff_eq_zero_of_hasSum_zero {l : ℕ} [Fact l.Prime] (β : ℕ → ℂ_[l]) (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ n, ‖β n‖ ≤ B * (n + 1 : ℕ))
    (h : ∀ k : ℕ, 1 ≤ k → HasSum (fun n => ((l : ℂ_[l]) ^ k) ^ (n + 1) * β n) 0) : β 0 = 0 := by
  have hl : (l : ℝ)⁻¹ ≤ 1 / 2 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).two_le
    rw [one_div]; exact inv_anti₀ (by norm_num) this
  have hbound : ∀ k : ℕ, 1 ≤ k → ‖β 0‖ ≤ 2 * B * ((l : ℝ)⁻¹) ^ k := by
    intro k hk
    have hnt : ‖((l : ℂ_[l]) ^ k)‖ = ((l : ℝ)⁻¹) ^ k := by rw [norm_pow, norm_prime_padicComplex₁₅]
    set t : ℝ := ((l : ℝ)⁻¹) ^ k with ht
    have ht0 : 0 < t := pow_pos (inv_pos.2 (by exact_mod_cast (Fact.out : l.Prime).pos)) k
    have ht1 : t ≤ 1 / 2 := by
      calc t ≤ (l : ℝ)⁻¹ := pow_le_of_le_one (by positivity) (by linarith) (by omega)
        _ ≤ 1 / 2 := hl
    have h1 := (hasSum_nat_add_iff' 1).2 (h k hk)
    simp only [Finset.range_one, Finset.sum_singleton, zero_sub, zero_add, pow_one] at h1
    have h2 : ‖-(((l : ℂ_[l]) ^ k) * β 0)‖ ≤ 2 * B * t ^ 2 := by
      rw [← h1.tsum_eq]
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n => ?_
      rw [norm_mul, norm_pow, hnt]
      calc t ^ (n + 1 + 1) * ‖β (n + 1)‖ ≤ t ^ (n + 2) * (B * (n + 2 : ℕ)) :=
            mul_le_mul le_rfl (hB _) (norm_nonneg _) (by positivity)
        _ = B * (t ^ (n + 2) * ((n + 2 : ℕ) : ℝ)) := by ring
        _ ≤ B * (2 * t ^ 2) := mul_le_mul_of_nonneg_left (pow_add_two_mul_le_two_mul_sq t ht0.le ht1 n) hB0
        _ = 2 * B * t ^ 2 := by ring
    rw [norm_neg, norm_mul, hnt] at h2
    have : t * ‖β 0‖ ≤ t * (2 * B * t) := by nlinarith
    exact le_of_mul_le_mul_left this ht0
  have hlim : Tendsto (fun k : ℕ => 2 * B * ((l : ℝ)⁻¹) ^ k) atTop (nhds 0) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (l : ℝ)⁻¹) (by linarith)
    simpa using this.const_mul (2 * B)
  have h0 : ‖β 0‖ ≤ 0 := ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨1, hbound⟩)
  exact norm_le_zero_iff.1 h0
end PadicSections.G.LocalCurveModels

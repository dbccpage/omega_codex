import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RootInDisc.ContractionMap
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

theorem exists_fixedPoint_rootContraction {S : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] (a : ℕ → S)
    (ha : ∀ n, ‖a n‖ ≤ 1) (h0 : ‖a 0‖ < 1) (h1 : ‖a 1‖ = 1) :
    ∃ w : S, ‖w‖ ≤ ‖a 0‖ ∧ RootContraction a w = w := by
  let B := Metric.closedBall (0 : S) ‖a 0‖
  have hB : ∀ x : B, ‖(x : S)‖ ≤ ‖a 0‖ := fun x => mem_closedBall_zero_iff.1 x.2
  let f : B → B := fun x =>
    ⟨RootContraction a x, mem_closedBall_zero_iff.2 (norm_rootContraction_le a ha h0 h1 (hB x))⟩
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty B := ⟨⟨0, Metric.mem_closedBall_self (norm_nonneg _)⟩⟩
  have hf : ContractingWith ‖a 0‖₊ f := by
    refine ⟨by rw [← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]; exact h0,
      LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, coe_nnnorm]
    exact lipschitz_norm_rootContraction_sub_le a ha h0 h1 (hB x) (hB y)
  obtain ⟨x, hx⟩ : ∃ x, f x = x := ⟨_, ContractingWith.fixedPoint_isFixedPt hf⟩
  exact ⟨x, hB x, congrArg Subtype.val hx⟩

theorem hasSum_zero_of_rootContraction_fixed {S : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] (a : ℕ → S)
    (ha : ∀ n, ‖a n‖ ≤ 1) (h0 : ‖a 0‖ < 1) (h1 : ‖a 1‖ = 1) (x : S) (hB : ‖x‖ ≤ ‖a 0‖)
    (hxe : RootContraction a x = x) : HasSum (fun n => a n * x ^ n) 0 := by
  have hw : ‖(x : S)‖ < 1 := hB.trans_lt h0
  have s : Summable fun n => a n * (x : S) ^ n := summable_of_norm_le_norm_pow hw _ fun n => by
    rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (ha _)
  have s1 : Summable fun n => a (n + 1) * (x : S) ^ (n + 1) := summable_of_norm_le_norm_pow hw _ fun n => by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (ha _)).trans
      (pow_le_pow_of_le_one (norm_nonneg _) hw.le (by omega))
  have ha1 : a 1 ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
  unfold RootContraction at hxe
  have e : a 1 * (x : S) = -(a 0 + ∑' n, a (n + 1 + 1) * (x : S) ^ (n + 1 + 1)) := by
    calc a 1 * (x : S) = a 1 * (-(a 1)⁻¹ * (a 0 + ∑' n, a (n + 1 + 1) * (x : S) ^ (n + 1 + 1))) := by
          rw [hxe]
      _ = _ := by rw [← mul_assoc, mul_neg, mul_inv_cancel₀ ha1, neg_one_mul]
  have ht : ∑' n, a n * (x : S) ^ n = 0 := by
    rw [s.tsum_eq_zero_add, s1.tsum_eq_zero_add]
    simp only [pow_zero, mul_one, zero_add, pow_one]
    linear_combination e
  have hs := s.hasSum
  rw [ht] at hs
  exact hs

end PadicSections.G.LocalCurveModels

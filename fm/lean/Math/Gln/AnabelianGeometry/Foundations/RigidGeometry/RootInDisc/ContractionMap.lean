import Mathlib
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section C
variable {S : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S]

theorem summable_of_norm_le_norm_pow {w : S} (hw : ‖w‖ < 1) (u : ℕ → S) (hu : ∀ n, ‖u n‖ ≤ ‖w‖ ^ n) : Summable u := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm hu (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hw)

theorem norm_pow_succ_sub_pow_succ_le₃ {w v : S} {ρ : ℝ} (hρ : ρ ≤ 1) (hw : ‖w‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) (n : ℕ) :
    ‖w ^ (n + 1) - v ^ (n + 1)‖ ≤ ‖w - v‖ ∧ ‖w ^ (n + 1 + 1) - v ^ (n + 1 + 1)‖ ≤ ρ * ‖w - v‖ := by
  have hw1 : ‖w‖ ≤ 1 := hw.trans hρ
  have hv1 : ‖v‖ ≤ 1 := hv.trans hρ
  have key : ∀ k : ℕ, w ^ (k + 1) - v ^ (k + 1) = w * (w ^ k - v ^ k) + (w - v) * v ^ k := by
    intro k; ring
  have h1 : ∀ k : ℕ, ‖w ^ (k + 1) - v ^ (k + 1)‖ ≤ ‖w - v‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [key]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]; exact (mul_le_mul hw1 ih (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
      · rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hv1)
  refine ⟨h1 n, ?_⟩
  rw [key]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]; exact mul_le_mul hw (h1 n) (norm_nonneg _) ((norm_nonneg _).trans hw)
  · rw [norm_mul, norm_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact (pow_le_of_le_one (norm_nonneg _) hv1 (Nat.succ_ne_zero n)).trans hv

def RootContraction (a : ℕ → S) (w : S) : S := -(a 1)⁻¹ * (a 0 + ∑' n, a (n + 1 + 1) * w ^ (n + 1 + 1))

theorem summable_higher_order_terms (a : ℕ → S) (ha : ∀ n, ‖a n‖ ≤ 1) {w : S} (hw : ‖w‖ < 1) :
    Summable fun n => a (n + 1 + 1) * w ^ (n + 1 + 1) :=
  summable_of_norm_le_norm_pow hw _ fun n => by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (ha _)).trans
      (pow_le_pow_of_le_one (norm_nonneg _) hw.le (by omega))

theorem norm_rootContraction_le (a : ℕ → S) (ha : ∀ n, ‖a n‖ ≤ 1) (h0 : ‖a 0‖ < 1) (h1 : ‖a 1‖ = 1) {w : S}
    (hw : ‖w‖ ≤ ‖a 0‖) : ‖RootContraction a w‖ ≤ ‖a 0‖ := by
  have hw1 : ‖w‖ ≤ 1 := hw.trans h0.le
  unfold RootContraction
  rw [norm_mul, norm_neg, norm_inv, h1, inv_one, one_mul]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun n => ?_)
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (ha _)).trans
    ((pow_le_of_le_one (norm_nonneg _) hw1 (by omega)).trans hw)

theorem lipschitz_norm_rootContraction_sub_le (a : ℕ → S) (ha : ∀ n, ‖a n‖ ≤ 1) (h0 : ‖a 0‖ < 1) (h1 : ‖a 1‖ = 1) {w v : S}
    (hw : ‖w‖ ≤ ‖a 0‖) (hv : ‖v‖ ≤ ‖a 0‖) :
    ‖RootContraction a w - RootContraction a v‖ ≤ ‖a 0‖ * ‖w - v‖ := by
  have sw := summable_higher_order_terms a ha (hw.trans_lt h0)
  have sv := summable_higher_order_terms a ha (hv.trans_lt h0)
  have e : RootContraction a w - RootContraction a v =
      -(a 1)⁻¹ * ∑' n, (a (n + 1 + 1) * w ^ (n + 1 + 1) - a (n + 1 + 1) * v ^ (n + 1 + 1)) := by
    rw [sw.tsum_sub sv]; unfold RootContraction; ring
  rw [e, norm_mul, norm_neg, norm_inv, h1, inv_one, one_mul]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun n => ?_)
  rw [← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans (norm_pow_succ_sub_pow_succ_le₃ h0.le hw hv n).2

end C
end PadicSections.G.LocalCurveModels

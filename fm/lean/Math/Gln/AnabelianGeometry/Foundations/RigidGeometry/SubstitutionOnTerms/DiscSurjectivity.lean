import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.DifferenceQuotientCoefficients
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
section O6fA
variable {S : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S]

theorem norm_pow_succ_sub_pow_succ_le {x y : S} {c : ℝ} (hc : 0 ≤ c) (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) (n : ℕ) :
    ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ ‖x - y‖ * c ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1 + 1) - y ^ (n + 1 + 1) = x * (x ^ (n + 1) - y ^ (n + 1)) + (x - y) * y ^ (n + 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖x‖ * ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ c * (‖x - y‖ * c ^ n) := mul_le_mul hx ih (norm_nonneg _) hc
        _ = ‖x - y‖ * c ^ (n + 1) := by ring
    · rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy _) (norm_nonneg _)

def HigherOrderTerms (u : ℤ → S) (x : S) : S := ∑' n : ℕ, u ((n + 2 : ℕ) : ℤ) * x ^ (n + 2)

theorem summable_mul_pow_of_norm_lt_one {u : ℤ → S} (hu : ∀ n, ‖u n‖ ≤ 1) {x : S} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => u n * x ^ n) := by
  have := summable_shift_mul_pow_of_norm_lt_one hu hx (-1)
  simpa using this

theorem summable_higherOrderTerms {u : ℤ → S} (hu : ∀ n, ‖u n‖ ≤ 1) {x : S} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => u ((n + 2 : ℕ) : ℤ) * x ^ (n + 2)) := by
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm (fun n => ?_) ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg x) hx).comp
    (tendsto_add_atTop_nat 2))
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hu _)

theorem tsum_eq_linear_add_higherOrderTerms {u : ℤ → S} (hu : ∀ n, ‖u n‖ ≤ 1) {x : S} (hx : ‖x‖ < 1) :
    ∑' n : ℕ, u n * x ^ n = u 0 + u 1 * x + HigherOrderTerms u x := by
  have hs := summable_mul_pow_of_norm_lt_one hu hx
  rw [← hs.sum_add_tsum_nat_add 2, HigherOrderTerms]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, pow_zero, pow_one, mul_one,
    zero_add]

theorem higherOrderTerms_le {u : ℤ → S} (hu : ∀ n, ‖u n‖ ≤ 1) {x : S} {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1) (hx : ‖x‖ ≤ c) :
    ‖HigherOrderTerms u x‖ ≤ c ^ 2 := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (pow_nonneg hc 2) (fun n => ?_)
  rw [norm_mul, norm_pow]
  calc ‖u _‖ * ‖x‖ ^ (n + 2) ≤ 1 * c ^ (n + 2) :=
        mul_le_mul (hu _) (pow_le_pow_left₀ (norm_nonneg _) hx _) (pow_nonneg (norm_nonneg _) _) zero_le_one
    _ ≤ c ^ 2 := by rw [one_mul]; exact pow_le_pow_of_le_one hc hc1.le (by omega)

theorem higherOrderTerms_lip {u : ℤ → S} (hu : ∀ n, ‖u n‖ ≤ 1) {x y : S} {c : ℝ} (hc : 0 ≤ c) (hc1 : c < 1)
    (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c) : ‖HigherOrderTerms u x - HigherOrderTerms u y‖ ≤ c * ‖x - y‖ := by
  have hx1 : ‖x‖ < 1 := lt_of_le_of_lt hx hc1
  have hy1 : ‖y‖ < 1 := lt_of_le_of_lt hy hc1
  have hsx := summable_higherOrderTerms hu hx1
  have hsy := summable_higherOrderTerms hu hy1
  rw [HigherOrderTerms, HigherOrderTerms, ← hsx.tsum_sub hsy]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (mul_nonneg hc (norm_nonneg _)) (fun n => ?_)
  rw [← mul_sub, norm_mul]
  calc ‖u _‖ * ‖x ^ (n + 2) - y ^ (n + 2)‖ ≤ 1 * (‖x - y‖ * c ^ (n + 1)) :=
        mul_le_mul (hu _) (norm_pow_succ_sub_pow_succ_le hc hx hy (n + 1)) (norm_nonneg _) zero_le_one
    _ ≤ c * ‖x - y‖ := by
        rw [one_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hc hc1.le (by omega)) (norm_nonneg _)

theorem exists_root_tsum_eq_in_unit_disc {u : ℤ → S} (hu : ∀ n, ‖u n‖ ≤ 1) (h0 : ‖u 0‖ < 1) (h1 : ‖u 1‖ = 1) {w : S} (hw : ‖w‖ < 1) :
    ∃ x, ‖x‖ < 1 ∧ ∑' n : ℕ, u n * x ^ n = w := by
  set c := max ‖w‖ ‖u 0‖ with hcdef
  have hc : 0 ≤ c := le_max_of_le_left (norm_nonneg _)
  have hc1 : c < 1 := max_lt hw h0
  have hu1 : u 1 ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
  let T : S → S := fun x => -(u 0 - w + HigherOrderTerms u x) / u 1
  have hT : ∀ x, ‖x‖ ≤ c → ‖T x‖ ≤ c := by
    intro x hx
    simp only [T, norm_div, norm_neg, h1, div_one]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_max_right _ _) ?_)
      rw [norm_neg]; exact le_max_left _ _
    · exact (higherOrderTerms_le hu hc hc1 hx).trans (pow_le_of_le_one hc hc1.le (by norm_num))
  have hTl : ∀ x y, ‖x‖ ≤ c → ‖y‖ ≤ c → ‖T x - T y‖ ≤ c * ‖x - y‖ := by
    intro x y hx hy
    have e : T x - T y = -(HigherOrderTerms u x - HigherOrderTerms u y) / u 1 := by simp only [T]; field_simp; ring
    rw [e, norm_div, norm_neg, h1, div_one]
    exact higherOrderTerms_lip hu hc hc1 hx hy
  have : CompleteSpace (Metric.closedBall (0 : S) c) := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty (Metric.closedBall (0 : S) c) := ⟨⟨0, Metric.mem_closedBall_self hc⟩⟩
  let f : Metric.closedBall (0 : S) c → Metric.closedBall (0 : S) c := fun x =>
    ⟨T x.1, by rw [mem_closedBall_zero_iff]; exact hT _ (mem_closedBall_zero_iff.1 x.2)⟩
  have hf : ContractingWith ⟨c, hc⟩ f := by
    refine ⟨by exact_mod_cast hc1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact hTl _ _ (mem_closedBall_zero_iff.1 x.2) (mem_closedBall_zero_iff.1 y.2)
  set x0 := ContractingWith.fixedPoint f hf
  have hfix : T x0.1 = x0.1 := congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hf)
  have hx0 : ‖x0.1‖ ≤ c := mem_closedBall_zero_iff.1 x0.2
  refine ⟨x0.1, lt_of_le_of_lt hx0 hc1, ?_⟩
  rw [tsum_eq_linear_add_higherOrderTerms hu (lt_of_le_of_lt hx0 hc1)]
  have h2 : u 1 * x0.1 = -(u 0 - w + HigherOrderTerms u x0.1) := by
    conv_lhs => rw [← hfix]
    simp only [T]; field_simp
  linear_combination h2

end O6fA
end PadicSections.G.LocalCurveModels

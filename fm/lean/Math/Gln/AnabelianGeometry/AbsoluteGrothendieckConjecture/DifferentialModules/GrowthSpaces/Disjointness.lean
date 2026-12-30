import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GrowthSpaces.TaylorExpansions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.GrowthSetsDisjoint

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

theorem gr_mix {C E : Type} [NontriviallyNormedField C] [NormedAddCommGroup E] [NormedSpace C E]
    [IsUltrametricDist E] (A : Module.End C E) (e : C) (V : E) {M s : ℝ} (hM : 0 ≤ M) (hs : 0 ≤ s)
    (hse : s ≤ ‖e‖) (h : ∀ k, ‖(A ^ k) V‖ ≤ M * s ^ k) (j m : ℕ) :
    ‖((A + e • (1 : Module.End C E)) ^ m) ((A ^ j) V)‖ ≤ M * (s ^ j * ‖e‖ ^ m) := by
  have hc : Commute A (e • (1 : Module.End C E)) := (Commute.one_right A).smul_right e
  rw [hc.add_pow', LinearMap.sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [LinearMap.smul_apply]
  refine (IsUltrametricDist.norm_nsmul_le _ _).trans ?_
  rw [_root_.smul_pow, one_pow, Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply,
    map_smul, norm_smul, norm_pow, ← Module.End.mul_apply, ← pow_add, ← hq]
  calc ‖e‖ ^ q.2 * ‖(A ^ (q.1 + j)) V‖ ≤ ‖e‖ ^ q.2 * (M * s ^ (q.1 + j)) := by gcongr; exact h _
    _ = M * (s ^ j * (s ^ q.1 * ‖e‖ ^ q.2)) := by ring
    _ ≤ M * (s ^ j * (‖e‖ ^ q.1 * ‖e‖ ^ q.2)) := by gcongr
    _ = _ := by rw [pow_add]

theorem gr_disj {C E : Type} [NontriviallyNormedField C] [NormedAddCommGroup E] [NormedSpace C E]
    [IsUltrametricDist E] (T S : Module.End C E) (c : C) (hTS : T = S + c • 1) (W : E) {M s : ℝ}
    (hM : 0 ≤ M) (hs : 0 ≤ s) (hsc : s < ‖c‖) (hT : ∀ k, ‖(T ^ k) W‖ ≤ M * s ^ k)
    (hS : ∀ k, ‖(S ^ k) W‖ ≤ M * s ^ k) : W = 0 := by
  have hc0 : 0 < ‖c‖ := hs.trans_lt hsc
  have hST : S = T + (-c) • 1 := by rw [hTS, neg_smul]; abel
  have hcomm : Commute T S := by
    rw [hST]
    exact (Commute.refl T).add_right ((Commute.one_right T).smul_right _)
  have hcs : c • (1 : Module.End C E) = T + -S := by rw [hTS]; abel
  have hN : ∀ n : ℕ, ‖c‖ ^ (2 * n) * ‖W‖ ≤ M * (s ^ n * ‖c‖ ^ n) := by
    intro n
    have h1 : (c ^ (2 * n)) • W = ((T + -S) ^ (2 * n)) W := by
      rw [← hcs, _root_.smul_pow, one_pow, LinearMap.smul_apply, Module.End.one_apply]
    have h2 := congrArg norm h1
    rw [norm_smul, norm_pow] at h2
    rw [h2, hcomm.neg_right.add_pow', LinearMap.sum_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rw [LinearMap.smul_apply]
    refine (IsUltrametricDist.norm_nsmul_le _ _).trans ?_
    have hnorm : ‖(T ^ q.1 * (-S) ^ q.2) W‖ = ‖(T ^ q.1 * S ^ q.2) W‖ := by
      rw [neg_pow]
      rcases neg_one_pow_eq_or (Module.End C E) q.2 with h | h
      · rw [h, one_mul]
      · rw [h, neg_one_mul, mul_neg, LinearMap.neg_apply, norm_neg]
    rw [hnorm]
    by_cases hjn : n ≤ q.1
    · have h3 := gr_mix T (-c) W hM hs (by rw [norm_neg]; exact hsc.le) hT q.1 q.2
      rw [← hST, norm_neg, ← Module.End.mul_apply, ← (hcomm.pow_pow _ _).eq] at h3
      exact h3.trans
        (mul_le_mul_of_nonneg_left (AbsoluteGrothendieck.PadicPeriodAnalysis.Split.pow_mul_pow_le_of_add_eq_two_mul hs hsc.le hjn hq) hM)
    · have h3 := gr_mix S c W hM hs hsc.le hS q.2 q.1
      rw [← hTS, ← Module.End.mul_apply] at h3
      exact h3.trans (mul_le_mul_of_nonneg_left
        (AbsoluteGrothendieck.PadicPeriodAnalysis.Split.pow_mul_pow_le_of_add_eq_two_mul hs hsc.le (by omega) (by omega)) hM)
  have hbound : ∀ n : ℕ, ‖W‖ ≤ M * (s / ‖c‖) ^ n := by
    intro n
    have h := hN n
    have hcn : 0 < ‖c‖ ^ n := pow_pos hc0 n
    rw [div_pow, mul_div_assoc', le_div_iff₀ hcn]
    rw [two_mul, pow_add] at h
    nlinarith [norm_nonneg W]
  have hlim : Filter.Tendsto (fun n : ℕ => M * (s / ‖c‖) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hc0).2 hsc)).const_mul M
  exact norm_le_zero_iff.mp (ge_of_tendsto' hlim hbound)

end
end AbsoluteGrothendieck.DifferentialModuleFamily

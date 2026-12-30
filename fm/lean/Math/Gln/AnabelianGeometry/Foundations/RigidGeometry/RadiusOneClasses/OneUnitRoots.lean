import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TorsionClasses.Generation
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels

section R
variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]

theorem exists_one_add_pow_eq_one_add (_h1 : ‖(1 : R)‖ ≤ 1) {s : ℝ} (hs : s ≤ 1) {a : R} (ha : ‖a‖ ≤ s) (n : ℕ) :
    ∃ c : R, ‖c‖ ≤ s ∧ (1 + a) ^ n = 1 + c := by
  induction n with
  | zero => exact ⟨0, by rw [norm_zero]; exact (norm_nonneg a).trans ha, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, he⟩ := ih
    refine ⟨c + a + c * a, ?_, by rw [pow_succ, he]; ring⟩
    have hca : ‖c * a‖ ≤ s := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg c, norm_nonneg a])
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc ha)) hca)

theorem exists_one_add_pow_sub_one_add_pow_eq (h1 : ‖(1 : R)‖ ≤ 1) {s : ℝ} (hs : s ≤ 1) {a a' : R} (ha : ‖a‖ ≤ s) (ha' : ‖a'‖ ≤ s) (n : ℕ) :
    ∃ q : R, ‖q‖ ≤ s ∧ (1 + a) ^ n - (1 + a') ^ n = (a - a') * (n + q) := by
  induction n with
  | zero => exact ⟨0, by rw [norm_zero]; exact (norm_nonneg a).trans ha, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq, he⟩ := ih
    obtain ⟨c, hc, hce⟩ := exists_one_add_pow_eq_one_add h1 hs ha' n
    refine ⟨q + q * a + n * a + c, ?_, ?_⟩
    · have s0 : 0 ≤ s := (norm_nonneg a).trans ha
      have hqa : ‖q * a‖ ≤ s := (norm_mul_le _ _).trans (by nlinarith [norm_nonneg q, norm_nonneg a])
      have hna : ‖(n : R) * a‖ ≤ s := (norm_mul_le _ _).trans (by nlinarith [ultrametric_norm_natCast_le_one₄ h1 n, norm_nonneg (n : R), norm_nonneg a])
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hc)
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hna)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hq hqa)
    · have : (1 + a) ^ (n + 1) - (1 + a') ^ (n + 1) = ((1 + a) ^ n - (1 + a') ^ n) * (1 + a) + (1 + a') ^ n * (a - a') := by ring
      rw [this, he, hce]; push_cast; ring


theorem exists_oneUnit_root [CompleteSpace R] (h1 : ‖(1 : R)‖ ≤ 1) (S : Subring R) (hS : IsClosed (S : Set R)) (p : ℕ) (e : R)
    (heS : e ∈ S) (hpe : (p : R) * e = 1) (hen : ∀ x, ‖e * x‖ ≤ ‖x‖) (u : R) (huS : u ∈ S) (hu : ‖u - 1‖ < 1) :
    ∃ v ∈ S, ‖v - 1‖ < 1 ∧ v ^ p = u := by
  set s := ‖u - 1‖ with hsdef
  have s0 : 0 ≤ s := norm_nonneg _
  have s1 : s ≤ 1 := hu.le
  set Φ : R → R := fun w => w - e * ((1 + w) ^ p - u) with hΦ
  have hΦc : Continuous Φ :=
    continuous_id.sub (continuous_const.mul (((continuous_const.add continuous_id).pow p).sub continuous_const))
  have hΦ0 : ‖Φ 0‖ ≤ s := by
    have : Φ 0 = e * (u - 1) := by simp only [hΦ]; ring
    rw [this]; exact hen _
  have hΦd : ∀ a a', ‖a‖ ≤ s → ‖a'‖ ≤ s → ‖Φ a - Φ a'‖ ≤ s * ‖a - a'‖ := by
    intro a a' ha ha'
    obtain ⟨q, hq, he⟩ := exists_one_add_pow_sub_one_add_pow_eq h1 s1 ha ha' p
    have : Φ a - Φ a' = -((a - a') * (e * q)) := by
      simp only [hΦ]
      linear_combination (-e) * he - (a - a') * hpe
    rw [this, norm_neg]
    calc ‖(a - a') * (e * q)‖ ≤ ‖a - a'‖ * ‖e * q‖ := norm_mul_le _ _
      _ ≤ ‖a - a'‖ * s := mul_le_mul_of_nonneg_left ((hen q).trans hq) (norm_nonneg _)
      _ = s * ‖a - a'‖ := mul_comm _ _
  set w : ℕ → R := fun n => Φ^[n] 0 with hw
  have hws : ∀ n, w (n + 1) = Φ (w n) := fun n => Function.iterate_succ_apply' Φ n 0
  have hw0 : w 0 = 0 := rfl
  have hball : ∀ n, ‖w n‖ ≤ s ∧ w n ∈ S := by
    intro n
    induction n with
    | zero => rw [hw0, norm_zero]; exact ⟨s0, S.zero_mem⟩
    | succ n ih =>
      rw [hws]
      refine ⟨?_, ?_⟩
      · have hd := hΦd (w n) 0 ih.1 (by rw [norm_zero]; exact s0)
        have e1 : Φ (w n) = (Φ (w n) - Φ 0) + Φ 0 := by ring
        rw [e1]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hd.trans ?_) hΦ0)
        rw [sub_zero]
        calc s * ‖w n‖ ≤ s * 1 := mul_le_mul_of_nonneg_left (ih.1.trans s1) s0
          _ = s := mul_one s
      · simp only [hΦ]
        exact S.sub_mem ih.2 (S.mul_mem heS (S.sub_mem (S.pow_mem (S.add_mem S.one_mem ih.2) p) huS))
  have hstep : ∀ n, ‖w (n + 1) - w n‖ ≤ s * s ^ n := by
    intro n
    induction n with
    | zero => rw [hws, hw0, sub_zero, pow_zero, mul_one]; exact hΦ0
    | succ n ih =>
      calc ‖w (n + 1 + 1) - w (n + 1)‖ = ‖Φ (w (n + 1)) - Φ (w n)‖ := by rw [hws (n + 1), hws n]
        _ ≤ s * ‖w (n + 1) - w n‖ := hΦd _ _ (hball _).1 (hball n).1
        _ ≤ s * (s * s ^ n) := mul_le_mul_of_nonneg_left ih s0
        _ = s * s ^ (n + 1) := by ring
  have hcs : CauchySeq w := cauchySeq_of_le_geometric s s hu (fun n => by rw [dist_comm, dist_eq_norm]; exact hstep n)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcs
  have hxS : x ∈ S := hS.mem_of_tendsto hx (Eventually.of_forall fun n => (hball n).2)
  have hxn : ‖x‖ ≤ s := le_of_tendsto hx.norm (Eventually.of_forall fun n => (hball n).1)
  have hfix : Φ x = x := by
    have h1' : Tendsto (fun n => w (n + 1)) atTop (𝓝 (Φ x)) := by
      simp_rw [hws]; exact (hΦc.tendsto x).comp hx
    have h2' : Tendsto (fun n => w (n + 1)) atTop (𝓝 x) := hx.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1' h2'
  refine ⟨1 + x, S.add_mem S.one_mem hxS, ?_, ?_⟩
  · rw [add_sub_cancel_left]; exact lt_of_le_of_lt hxn hu
  · have h0 : e * ((1 + x) ^ p - u) = 0 := by
      have h := hfix
      simp only [hΦ] at h
      linear_combination -h
    have : (1 + x) ^ p - u = 0 := by linear_combination (p : R) * h0 - ((1 + x) ^ p - u) * hpe
    exact sub_eq_zero.1 this

end R
end PadicSections.G.LocalCurveModels

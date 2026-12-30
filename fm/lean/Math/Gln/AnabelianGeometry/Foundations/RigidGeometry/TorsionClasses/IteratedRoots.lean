import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RadiusOneClasses.OneUnitRoots
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels

section R
variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]

theorem exists_root_norm_sub_one_le [CompleteSpace R] (h1 : ‖(1 : R)‖ ≤ 1) (S : Subring R) (hS : IsClosed (S : Set R)) (p : ℕ) (e : R)
    (heS : e ∈ S) (hpe : (p : R) * e = 1) (lam : ℝ) (hlam : 1 ≤ lam) (hen : ∀ x, ‖e * x‖ ≤ lam * ‖x‖) (u : R) (huS : u ∈ S)
    (hu : lam * (lam * ‖u - 1‖) < 1) : ∃ v ∈ S, ‖v - 1‖ ≤ lam * ‖u - 1‖ ∧ v ^ p = u := by
  set s := lam * ‖u - 1‖ with hsdef
  have s0 : 0 ≤ s := mul_nonneg (zero_le_one.trans hlam) (norm_nonneg _)
  have hθ : lam * s < 1 := hu
  have s1 : s ≤ 1 := le_trans (le_mul_of_one_le_left s0 hlam) hθ.le
  have θ0 : 0 ≤ lam * s := mul_nonneg (zero_le_one.trans hlam) s0
  set Φ : R → R := fun w => w - e * ((1 + w) ^ p - u) with hΦ
  have hΦc : Continuous Φ :=
    continuous_id.sub (continuous_const.mul (((continuous_const.add continuous_id).pow p).sub continuous_const))
  have hΦ0 : ‖Φ 0‖ ≤ s := by
    have : Φ 0 = e * (u - 1) := by simp only [hΦ]; ring
    rw [this]; exact hen _
  have hΦd : ∀ a a', ‖a‖ ≤ s → ‖a'‖ ≤ s → ‖Φ a - Φ a'‖ ≤ (lam * s) * ‖a - a'‖ := by
    intro a a' ha ha'
    obtain ⟨q, hq, he⟩ := exists_one_add_pow_sub_one_add_pow_eq h1 s1 ha ha' p
    have : Φ a - Φ a' = -((a - a') * (e * q)) := by
      simp only [hΦ]
      linear_combination (-e) * he - (a - a') * hpe
    rw [this, norm_neg]
    calc ‖(a - a') * (e * q)‖ ≤ ‖a - a'‖ * ‖e * q‖ := norm_mul_le _ _
      _ ≤ ‖a - a'‖ * (lam * s) := mul_le_mul_of_nonneg_left ((hen q).trans (mul_le_mul_of_nonneg_left hq (zero_le_one.trans hlam))) (norm_nonneg _)
      _ = (lam * s) * ‖a - a'‖ := mul_comm _ _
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
        calc (lam * s) * ‖w n‖ ≤ 1 * s := mul_le_mul hθ.le ih.1 (norm_nonneg _) zero_le_one
          _ = s := one_mul s
      · simp only [hΦ]
        exact S.sub_mem ih.2 (S.mul_mem heS (S.sub_mem (S.pow_mem (S.add_mem S.one_mem ih.2) p) huS))
  have hstep : ∀ n, ‖w (n + 1) - w n‖ ≤ s * (lam * s) ^ n := by
    intro n
    induction n with
    | zero => rw [hws, hw0, sub_zero, pow_zero, mul_one]; exact hΦ0
    | succ n ih =>
      calc ‖w (n + 1 + 1) - w (n + 1)‖ = ‖Φ (w (n + 1)) - Φ (w n)‖ := by rw [hws (n + 1), hws n]
        _ ≤ (lam * s) * ‖w (n + 1) - w n‖ := hΦd _ _ (hball _).1 (hball n).1
        _ ≤ (lam * s) * (s * (lam * s) ^ n) := mul_le_mul_of_nonneg_left ih θ0
        _ = s * (lam * s) ^ (n + 1) := by ring
  have hcs : CauchySeq w := cauchySeq_of_le_geometric (lam * s) s hθ (fun n => by rw [dist_comm, dist_eq_norm]; exact hstep n)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcs
  have hxS : x ∈ S := hS.mem_of_tendsto hx (Eventually.of_forall fun n => (hball n).2)
  have hxn : ‖x‖ ≤ s := le_of_tendsto hx.norm (Eventually.of_forall fun n => (hball n).1)
  have hfix : Φ x = x := by
    have h1' : Tendsto (fun n => w (n + 1)) atTop (𝓝 (Φ x)) := by
      simp_rw [hws]; exact (hΦc.tendsto x).comp hx
    have h2' : Tendsto (fun n => w (n + 1)) atTop (𝓝 x) := hx.comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h1' h2'
  refine ⟨1 + x, S.add_mem S.one_mem hxS, ?_, ?_⟩
  · rw [add_sub_cancel_left]; exact hxn
  · have h0 : e * ((1 + x) ^ p - u) = 0 := by
      have h := hfix
      simp only [hΦ] at h
      linear_combination -h
    have : (1 + x) ^ p - u = 0 := by linear_combination (p : R) * h0 - ((1 + x) ^ p - u) * hpe
    exact sub_eq_zero.1 this

theorem exists_iterated_root_norm_sub_one_le [CompleteSpace R] (h1 : ‖(1 : R)‖ ≤ 1) (S : Subring R) (hS : IsClosed (S : Set R)) (q : ℕ) (e : R)
    (heS : e ∈ S) (hpe : (q : R) * e = 1) (lam : ℝ) (hlam : 1 ≤ lam) (hen : ∀ x, ‖e * x‖ ≤ lam * ‖x‖) :
    ∀ (n : ℕ) (u : R), u ∈ S → lam ^ (n + 1) * ‖u - 1‖ < 1 → ∃ v ∈ S, ‖v - 1‖ ≤ lam ^ n * ‖u - 1‖ ∧ v ^ q ^ n = u := by
  intro n
  induction n with
  | zero => intro u hu _; exact ⟨u, hu, by simp, by simp⟩
  | succ n ih =>
    intro u hu hsm
    have l0 : 0 ≤ lam := zero_le_one.trans hlam
    have hn1 : 1 ≤ lam ^ n := one_le_pow₀ hlam
    have hu0 := norm_nonneg (u - 1)
    have hc : lam * (lam * ‖u - 1‖) < 1 := by
      have : lam * (lam * ‖u - 1‖) ≤ lam ^ (n + 1 + 1) * ‖u - 1‖ := by
        rw [← mul_assoc, pow_succ, pow_succ]
        have : lam * lam ≤ lam ^ n * lam * lam := by nlinarith
        exact mul_le_mul_of_nonneg_right this hu0
      exact lt_of_le_of_lt this hsm
    obtain ⟨r, hrS, hr1, hru⟩ := exists_root_norm_sub_one_le h1 S hS q e heS hpe lam hlam hen u hu hc
    have hsm' : lam ^ (n + 1) * ‖r - 1‖ < 1 := by
      have : lam ^ (n + 1) * ‖r - 1‖ ≤ lam ^ (n + 1 + 1) * ‖u - 1‖ := by
        rw [pow_succ lam (n + 1), mul_assoc]
        exact mul_le_mul_of_nonneg_left hr1 (pow_nonneg l0 _)
      exact lt_of_le_of_lt this hsm
    obtain ⟨v, hvS, hv1, hvr⟩ := ih r hrS hsm'
    refine ⟨v, hvS, ?_, ?_⟩
    · calc ‖v - 1‖ ≤ lam ^ n * ‖r - 1‖ := hv1
        _ ≤ lam ^ n * (lam * ‖u - 1‖) := mul_le_mul_of_nonneg_left hr1 (pow_nonneg l0 _)
        _ = lam ^ (n + 1) * ‖u - 1‖ := by ring
    · rw [pow_succ, pow_mul, hvr, hru]

end R
end PadicSections.G.LocalCurveModels

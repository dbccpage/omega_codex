import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesFactorization.Truncation
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.LocalCurveModels

theorem seriesHasRootInOpenDisc_holds : SeriesHasRootInOpenDisc := by
  intro S _ hum hcs hac g e he0 hg he hlt
  set μ : ℝ := max ‖g 0‖ (1 / 2) with hμd
  have hμ1 : μ < 1 := max_lt (hlt 0 he0) (by norm_num)
  have hμ0 : 0 < μ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  set θ : ℝ := μ ^ ((1 : ℝ) / (2 * e)) with hθd
  have hθ0 : 0 ≤ θ := Real.rpow_nonneg hμ0.le _
  have he' : (2 * (e : ℝ)) ≠ 0 := by positivity
  have hθe : θ ^ (2 * e) = μ := by
    rw [hθd, ← Real.rpow_natCast, ← Real.rpow_mul hμ0.le]
    push_cast
    rw [one_div, inv_mul_cancel₀ he', Real.rpow_one]
  have hθ1 : θ < 1 := Real.rpow_lt_one hμ0.le hμ1 (by positivity)
  have hroot : ∀ (a : ℝ) (k : ℕ), 0 ≤ a → a ^ (2 * e) ≤ (θ ^ k) ^ (2 * e) → a ≤ θ ^ k := fun a k ha h =>
    (pow_le_pow_iff_left₀ ha (pow_nonneg hθ0 k) (by omega)).1 h
  set Nk : ℕ → ℕ := fun k => 2 * e * (k + 1) with hNk
  have hcb := norm_coeff_seriesTruncation_le_one g hg
  have hce : ∀ k, ‖(SeriesTruncation g (Nk k)).coeff e‖ = 1 := fun k => by
    rw [coeff_seriesTruncation, if_pos ((by omega : e ≤ 2 * e).trans (Nat.le_mul_of_pos_right _ (by omega)))]; exact he
  have hstart : ∃ w, ‖w‖ ≤ θ ∧ (SeriesTruncation g (Nk 0)).IsRoot w := by
    have hv0 : (SeriesTruncation g (Nk 0)).eval 0 = g 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_seriesTruncation, if_pos (Nat.zero_le _)]
    obtain ⟨w, hw, hd⟩ := exists_root_near_of_norm_eval_lt_one _ e he0 (hcb _) (hce 0) (by rw [norm_zero]; exact zero_lt_one) (by rw [hv0]; exact hlt 0 he0)
    refine ⟨w, ?_, hw⟩
    rw [sub_zero, hv0] at hd
    have h1 : ‖w‖ ^ (2 * e) ≤ (θ ^ 1) ^ (2 * e) := by rw [pow_one, hθe]; exact hd.trans (le_max_left _ _)
    simpa using hroot _ 1 (norm_nonneg _) h1
  have hstep : ∀ k (w : S), ‖w‖ ≤ θ → (SeriesTruncation g (Nk k)).IsRoot w →
      ∃ w', ‖w'‖ ≤ θ ∧ (SeriesTruncation g (Nk (k + 1))).IsRoot w' ∧ ‖w' - w‖ ≤ θ ^ (k + 1) := by
    intro k w hw hr
    have ht := norm_eval_seriesTruncation_sub_le_pow g hg hw hθ1.le (Nk k) (Nk (k + 1)) (Nat.mul_le_mul_left _ (by omega))
    rw [hr.eq_zero, sub_zero] at ht
    have hv : ‖(SeriesTruncation g (Nk (k + 1))).eval w‖ < 1 := lt_of_le_of_lt ht (pow_lt_one₀ hθ0 hθ1 (by omega))
    obtain ⟨w', hw', hd⟩ := exists_root_near_of_norm_eval_lt_one _ e he0 (hcb _) (hce _) (lt_of_le_of_lt hw hθ1) hv
    have hd2 : ‖w' - w‖ ≤ θ ^ (k + 1) := by
      refine hroot _ _ (norm_nonneg _) (hd.trans (ht.trans ?_))
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hθ0 hθ1.le (by simp only [hNk]; rw [Nat.mul_comm (2 * e)]; exact Nat.le_succ _)
    refine ⟨w', ?_, hw', hd2⟩
    have e1 : w' = w + (w' - w) := by ring
    rw [e1]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hw (hd2.trans (pow_le_of_le_one hθ0 hθ1.le (by omega))))
  obtain ⟨w0, hw0, hr0⟩ := hstart
  choose nx hnx hrx hdx using hstep
  let z : (k : ℕ) → {w : S // ‖w‖ ≤ θ ∧ (SeriesTruncation g (Nk k)).IsRoot w} := fun k =>
    Nat.rec (motive := fun k => {w : S // ‖w‖ ≤ θ ∧ (SeriesTruncation g (Nk k)).IsRoot w}) ⟨w0, hw0, hr0⟩
      (fun k zk => ⟨nx k zk.1 zk.2.1 zk.2.2, hnx _ _ _ _, hrx _ _ _ _⟩) k
  have hzs : ∀ k, ‖(z (k + 1)).1 - (z k).1‖ ≤ θ ^ (k + 1) := fun k => hdx _ _ _ _
  have hC : CauchySeq fun k => (z k).1 := by
    refine cauchySeq_of_le_geometric θ θ hθ1 fun k => ?_
    rw [dist_eq_norm, norm_sub_rev, ← pow_succ']
    exact hzs k
  obtain ⟨zl, hlim⟩ := cauchySeq_tendsto_of_complete hC
  have hzl : ‖zl‖ ≤ θ := le_of_tendsto (hlim.norm) (Filter.Eventually.of_forall fun k => (z k).2.1)
  have hsum : Summable fun n => g n * zl ^ n := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hθ0 hθ1) fun n => ?_
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hg n)).trans (pow_le_pow_left₀ (norm_nonneg _) hzl n)
  set s := ∑' n, g n * zl ^ n with hsd
  have key : ∀ k, ‖s‖ ≤ max (θ ^ (Nk k + 1)) ‖zl - (z k).1‖ := by
    intro k
    have hsplit : s = (SeriesTruncation g (Nk k)).eval zl + ∑' i, g (i + (Nk k + 1)) * zl ^ (i + (Nk k + 1)) := by
      rw [eval_seriesTruncation, hsd, ← hsum.sum_add_tsum_nat_add (Nk k + 1)]
    have htl : ‖∑' i, g (i + (Nk k + 1)) * zl ^ (i + (Nk k + 1))‖ ≤ θ ^ (Nk k + 1) := by
      refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (pow_nonneg hθ0 _) fun i => ?_
      rw [norm_mul, norm_pow]
      refine (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hg _)).trans ?_
      exact (pow_le_pow_left₀ (norm_nonneg _) hzl _).trans (pow_le_pow_of_le_one hθ0 hθ1.le (by omega))
    have hev : ‖(SeriesTruncation g (Nk k)).eval zl‖ ≤ ‖zl - (z k).1‖ := by
      have := seriesTruncation_eval_lipschitz g hg (hzl.trans hθ1.le) ((z k).2.1.trans hθ1.le) (Nk k)
      rwa [(z k).2.2.eq_zero, sub_zero] at this
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hev.trans (le_max_right _ _)) (htl.trans (le_max_left _ _)))
  have h1 : Tendsto (fun k => max (θ ^ (Nk k + 1)) ‖zl - (z k).1‖) atTop (nhds 0) := by
    have ha : Tendsto (fun k => θ ^ (Nk k + 1)) atTop (nhds 0) := by
      refine squeeze_zero (fun k => pow_nonneg hθ0 _) (fun k => pow_le_pow_of_le_one hθ0 hθ1.le
        ((Nat.le_succ k).trans ((Nat.le_mul_of_pos_left (k + 1) (by omega : 0 < 2 * e)).trans (Nat.le_succ _))))
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1)
    have hb : Tendsto (fun k => ‖zl - (z k).1‖) atTop (nhds 0) := by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 hlim)
      exact this.congr fun k => norm_sub_rev _ _
    have := ha.max hb
    rwa [max_self] at this
  have hs0 : s = 0 := norm_le_zero_iff.1 (ge_of_tendsto' h1 key)
  exact ⟨zl, lt_of_le_of_lt hzl hθ1, hs0 ▸ hsum.hasSum⟩
end PadicSections.G.LocalCurveModels

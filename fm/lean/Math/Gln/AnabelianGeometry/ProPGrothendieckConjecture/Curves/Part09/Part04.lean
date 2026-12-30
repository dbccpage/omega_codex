import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part09

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open Filter Topology Metric IsUltrametricDist
variable {k : Type} [NormedField k]
theorem hz_pow [IsUltrametricDist k] {c d : k} {η : ℝ} (hc : ‖c‖ ≤ η) (hd : ‖d‖ ≤ η) (n : ℕ) : ‖c ^ (n + 1) - d ^ (n + 1)‖ ≤ η ^ n * ‖c - d‖ := by
  induction n with
  | zero => simp
  | succ n i =>
    rw [show c ^ (n + 1 + 1) - d ^ (n + 1 + 1) = c * (c ^ (n + 1) - d ^ (n + 1)) + d ^ (n + 1) * (c - d) by ring]
    refine (norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
    · rw [pow_succ' η, mul_assoc]
      exact mul_le_mul hc i (norm_nonneg _) ((norm_nonneg _).trans hc)
    · rw [norm_pow]
      gcongr
theorem lipschitz_norm_series_sub_linear_part_le [IsUltrametricDist k] {t : ℕ → k} {c d u w : k} {η ρ V : ℝ} (r : 0 < ρ) (e : η ≤ ρ) (ht : ∀ n, ‖t n‖ * ρ ^ n ≤ V) (hc : ‖c‖ ≤ η) (hd : ‖d‖ ≤ η)
    (hu : HasSum (fun n => t n * c ^ n) u) (hw : HasSum (fun n => t n * d ^ n) w) : ‖u - w - t 1 * (c - d)‖ ≤ V * η / ρ ^ 2 * ‖c - d‖ := by
  have h := (hasSum_nat_add_iff' 2).2 (hu.sub hw)
  have e0 := (norm_nonneg _).trans hc
  rw [show t 1 * (c - d) = ∑ i ∈ Finset.range 2, (t i * c ^ i - t i * d ^ i) by simp [Finset.sum_range_succ, mul_sub], ← h.tsum_eq]
  refine norm_tsum_le_of_forall_le fun n => ?_
  rw [← mul_sub, norm_mul]
  refine (mul_le_mul_of_nonneg_left (hz_pow hc hd (n + 1)) (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  gcongr
  rw [le_div_iff₀ (by positivity)]
  calc _ = ‖t (n + 2)‖ * (η ^ n * ρ ^ 2) * η := by ring
    _ ≤ ‖t (n + 2)‖ * (ρ ^ n * ρ ^ 2) * η := by gcongr
    _ ≤ _ := by rw [← pow_add]; gcongr; exact ht _
theorem exists_zero_of_near_linear [CompleteSpace k] {G : k → k} {β : k} {ε : ℝ} (b : β ≠ 0) (h : ∀ c d, ‖c‖ ≤ 2 * ε → ‖d‖ ≤ 2 * ε → ‖G c - G d - β * (c - d)‖ ≤ ‖β‖ / 2 * ‖c - d‖) (o : ‖G 0‖ ≤ ‖β‖ * ε) :
    ∃ c, ‖c‖ ≤ 2 * ε ∧ G c = 0 := by
  have b' := norm_pos_iff.2 b
  have e0 : ‖(0 : k)‖ ≤ 2 * ε := by
    have := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans o) b'
    rw [norm_zero]; positivity
  have l : ∀ c d, ‖c‖ ≤ 2 * ε → ‖d‖ ≤ 2 * ε → ‖c - G c / β - (d - G d / β)‖ ≤ 1 / 2 * ‖c - d‖ := fun c d i j => by
    rw [show c - G c / β - (d - G d / β) = -(G c - G d - β * (c - d)) / β by field, norm_div, norm_neg, div_le_iff₀ b']
    linarith [h c d i j]
  have m : Set.MapsTo (fun c => c - G c / β) (closedBall 0 (2 * ε)) (closedBall 0 (2 * ε)) := fun c i => by
    rw [mem_closedBall_zero_iff] at i ⊢
    have := l c 0 i e0
    have q : ‖0 - G 0 / β‖ ≤ ε := by rwa [zero_sub, norm_neg, norm_div, div_le_iff₀' b']
    rw [sub_zero] at this
    linarith [norm_le_norm_sub_add (c - G c / β) (0 - G 0 / β)]
  obtain ⟨c, i, j, -⟩ := ContractingWith.exists_fixedPoint' (K := 1 / 2) isClosed_closedBall.isComplete m ⟨by norm_num, .of_dist_le_mul fun c d => by
    simpa [Subtype.dist_eq, dist_eq_norm] using l c d (mem_closedBall_zero_iff.1 c.2) (mem_closedBall_zero_iff.1 d.2)⟩ (mem_closedBall_zero_iff.2 e0) (edist_ne_top _ _)
  exact ⟨c, mem_closedBall_zero_iff.1 i, by simpa [b] using j.eq⟩
theorem exists_unique_zero_of_approximants [CompleteSpace k] {F : Type} (P : F → ℝ → Prop) (f : k → F → k) {β : k} {η ε : ℝ} (b : β ≠ 0) (e : 2 * ε ≤ η) (e0 : 0 ≤ η)
    (cl : ∀ c a r a' r', ‖c‖ ≤ η → P a r → P a' r' → ‖f c a - f c a'‖ ≤ max r r')
    (lp : ∀ r > 0, ∃ a, P a r ∧ ∀ c d, ‖c‖ ≤ η → ‖d‖ ≤ η → ‖f c a - f d a - β * (c - d)‖ ≤ ‖β‖ / 2 * ‖c - d‖) (o : ∃ a r, P a r ∧ ‖f 0 a‖ + r ≤ ‖β‖ * ε) :
    ∃ c, ‖c‖ ≤ 2 * ε ∧ (∀ a r, P a r → ‖f c a‖ ≤ r) ∧ ∀ d, ‖d‖ ≤ η → (∀ a r, P a r → ‖f d a‖ ≤ r) → d = c := by
  choose A a1 a2 using fun m : ℕ => lp (1 / (m + 1)) (by positivity)
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose! G hG using fun c (i : ‖c‖ ≤ η) => cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 (s := fun m => f c (A m)) _ (fun n m N u w => by
    rw [dist_eq_norm]
    exact (cl c _ _ _ _ i (a1 n) (a1 m)).trans (max_le (by gcongr) (by gcongr))) t)
  have g : ∀ c a r, ‖c‖ ≤ η → P a r → ‖f c a - G c‖ ≤ r := fun c a r i h => by
    have := le_of_tendsto_of_tendsto' ((hG c i).const_sub (f c a)).norm (tendsto_const_nhds.max t) fun m => cl c _ _ _ _ i h (a1 m)
    rwa [max_eq_left (by simpa using cl c _ _ _ _ i h h)] at this
  have l : ∀ c d, ‖c‖ ≤ η → ‖d‖ ≤ η → ‖G c - G d - β * (c - d)‖ ≤ ‖β‖ / 2 * ‖c - d‖ := fun c d i j =>
    le_of_tendsto' (((hG c i).sub (hG d j)).sub_const _).norm fun m => a2 m c d i j
  obtain ⟨a, r, o1, o2⟩ := o
  obtain ⟨c, i, j⟩ := exists_zero_of_near_linear b (fun c d i j => l c d (i.trans e) (j.trans e)) (by
    have := g 0 a r (by simpa using e0) o1
    linarith [norm_le_norm_add_norm_sub (f 0 a) (G 0)])
  refine ⟨c, i, fun a r h => by simpa [j] using g c a r (i.trans e) h, fun d u w => ?_⟩
  have z : G d = 0 := norm_le_zero_iff.1 (le_of_tendsto_of_tendsto' (hG d u).norm t fun m => w _ _ (a1 m))
  have := l d c u (i.trans e)
  rw [z, j, sub_self, zero_sub, norm_neg, norm_mul] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_pos_iff.2 b]))
end ProPGrothendieck.CurveTowers.O

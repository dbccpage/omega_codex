import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.RetractionTameTwist
open Filter Topology
set_option linter.unusedSectionVars false

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜] [CompleteSpace 𝕜]

theorem spreadA_term_le (c : ℕ → 𝕜) {ρ : ℝ} {t : 𝕜} (ht : ‖t‖ ≤ ρ) (n : ℕ) : ‖c n * t ^ n‖ ≤ ‖c n‖ * ρ ^ n := by
  rw [norm_mul, norm_pow]; gcongr

theorem spreadA_summable (c : ℕ → 𝕜) {ρ : ℝ} (hc : Tendsto (fun n => ‖c n‖ * ρ ^ n) atTop (𝓝 0)) {t : 𝕜} (ht : ‖t‖ ≤ ρ) :
    Summable (fun n => c n * t ^ n) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (Nat.cofinite_eq_atTop ▸ squeeze_zero_norm (spreadA_term_le c ht) hc)

theorem spreadA_strict (u : ℕ → ℝ) (h0 : Tendsto u atTop (𝓝 0)) {B : ℝ} (hB : 0 < B) (h : ∀ n, u n < B) :
    ∃ B' < B, 0 ≤ B' ∧ ∀ n, u n ≤ B' := by
  obtain ⟨n₀, hn₀⟩ := (h0.eventually (Iio_mem_nhds (half_pos hB))).exists_forall_of_atTop
  let l : Finset ℝ := insert (B / 2) ((Finset.range n₀).image u)
  have hl : l.Nonempty := Finset.insert_nonempty _ _
  refine ⟨l.max' hl, ?_, le_trans (half_pos hB).le (l.le_max' _ (Finset.mem_insert_self _ _)), fun n => ?_⟩
  · rw [Finset.max'_lt_iff]
    intro y hy
    simp only [l, Finset.mem_insert, Finset.mem_image] at hy
    rcases hy with rfl | ⟨n, -, rfl⟩
    · exact half_lt_self hB
    · exact h n
  · by_cases hn : n < n₀
    · exact l.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem u (Finset.mem_range.2 hn)))
    · exact le_trans (hn₀ n (not_lt.1 hn)).le (l.le_max' _ (Finset.mem_insert_self _ _))

theorem spreadA_strassmann_aux {ρ : ℝ} (hρ : 0 < ρ) : ∀ (N : ℕ) (c : ℕ → 𝕜),
    Tendsto (fun n => ‖c n‖ * ρ ^ n) atTop (𝓝 0) → c N ≠ 0 →
    (∀ n, ‖c n‖ * ρ ^ n ≤ ‖c N‖ * ρ ^ N) → (∀ n, N < n → ‖c n‖ * ρ ^ n < ‖c N‖ * ρ ^ N) →
    {t : 𝕜 | ‖t‖ ≤ ρ ∧ HasSum (fun n => c n * t ^ n) 0}.Finite := by
  intro N
  induction N with
  | zero =>
    intro c hc hN _ hlt
    refine Set.Finite.subset Set.finite_empty fun t ht => ?_
    obtain ⟨hb, hs⟩ := ht
    have hpos : 0 < ‖c 0‖ := norm_pos_iff.2 hN
    obtain ⟨B', hB', hB0, hle⟩ := spreadA_strict (fun n => ‖c (n+1)‖ * ρ ^ (n+1))
      (hc.comp (tendsto_add_atTop_nat 1)) hpos (fun n => by simpa using hlt (n+1) n.succ_pos)
    have h1 : HasSum (fun n => c (n+1) * t ^ (n+1)) (-(c 0)) := by
      simpa using (hasSum_nat_add_iff' 1).2 hs
    have h2 : ‖-(c 0)‖ ≤ B' := by
      rw [← h1.tsum_eq]
      exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hB0
        fun n => (spreadA_term_le c hb (n+1)).trans (hle n)
    rw [norm_neg] at h2
    exact absurd h2 (not_le.2 hB')
  | succ N ih =>
    intro c hc hN hmax hlt
    by_cases hne : {t : 𝕜 | ‖t‖ ≤ ρ ∧ HasSum (fun n => c n * t ^ n) 0}.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]; exact Set.finite_empty
    obtain ⟨a, ha, hsa⟩ := hne
    let u : ℕ → ℕ → 𝕜 := fun m k => c (m + 1 + k) * a ^ k
    let e : ℕ → 𝕜 := fun m => ∑' k, u m k
    have hu : ∀ m k, ‖u m k‖ * ρ ^ (m+1) ≤ ‖c (m+1+k)‖ * ρ ^ (m+1+k) := by
      intro m k
      simp only [u, norm_mul, norm_pow]
      rw [pow_add ρ (m+1) k, mul_assoc, mul_comm (‖a‖ ^ k)]
      gcongr
    have hsum : ∀ m, Summable (u m) := by
      intro m
      refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ?_
      rw [Nat.cofinite_eq_atTop]
      refine squeeze_zero_norm (fun k => (le_div_iff₀ (pow_pos hρ (m+1))).2 (hu m k)) ?_
      simpa using ((hc.comp (tendsto_add_atTop_nat (m+1))).congr fun k => by simp [add_comm k]).div_const (ρ ^ (m+1))
    have hbd : ∀ m B, 0 ≤ B → (∀ k, ‖c (m+1+k)‖ * ρ ^ (m+1+k) ≤ B) → ‖e m‖ * ρ ^ (m+1) ≤ B := by
      intro m B hB h
      rw [← le_div_iff₀ (pow_pos hρ (m+1))]
      exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg hB (pow_pos hρ _).le)
        fun k => (le_div_iff₀ (pow_pos hρ (m+1))).2 ((hu m k).trans (h k))
    have hrec : ∀ m, e m = c (m+1) + a * e (m+1) := by
      intro m
      simp only [e]
      rw [(hsum m).tsum_eq_zero_add, ← tsum_mul_left]
      congr 1
      · simp [u]
      · refine tsum_congr fun k => ?_
        simp only [u]; rw [show m + 1 + (k + 1) = m + 1 + 1 + k by omega]; ring
    have hMpos : 0 < ‖c (N+1)‖ * ρ ^ (N+1) := mul_pos (norm_pos_iff.2 hN) (pow_pos hρ _)
    have hstrict : ∀ m, N < m → ‖e m‖ * ρ ^ (m+1) < ‖c (N+1)‖ * ρ ^ (N+1) := by
      intro m hm
      obtain ⟨B', hB', hB0, hle⟩ := spreadA_strict (fun k => ‖c (m+1+k)‖ * ρ ^ (m+1+k))
        ((hc.comp (tendsto_add_atTop_nat (m+1))).congr fun k => by simp [add_comm k]) hMpos
        (fun k => hlt _ (by omega))
      exact (hbd m B' hB0 hle).trans_lt hB'
    have heN : ‖e N‖ = ‖c (N+1)‖ := by
      rw [hrec N]
      have h : ‖a * e (N+1)‖ < ‖c (N+1)‖ := by
        have h1 := hstrict (N+1) (Nat.lt_succ_self N)
        rw [pow_succ ρ (N+1), mul_comm (ρ ^ (N+1)) ρ, ← mul_assoc] at h1
        have h2 := lt_of_mul_lt_mul_right h1 (pow_pos hρ (N+1)).le
        rw [norm_mul, mul_comm]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha (norm_nonneg _)) h2
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h)]
      exact max_eq_left h.le
    have het : Tendsto (fun m => ‖e m‖ * ρ ^ m) atTop (𝓝 0) := by
      rw [NormedAddGroup.tendsto_nhds_zero]
      intro η hη
      obtain ⟨n₀, hn₀⟩ := (hc.eventually (Iio_mem_nhds (mul_pos (half_pos hη) hρ))).exists_forall_of_atTop
      filter_upwards [eventually_ge_atTop n₀] with m hm
      have h1 := hbd m _ (mul_pos (half_pos hη) hρ).le fun k => (hn₀ (m+1+k) (by omega)).le
      rw [pow_succ, ← mul_assoc] at h1
      have h2 := le_of_mul_le_mul_right h1 hρ
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_pos hρ m).le)]
      linarith
    have hfin := ih e het (by rw [← norm_pos_iff, heN]; exact norm_pos_iff.2 hN)
      (fun m => by
        have h1 := hbd m _ hMpos.le fun k => hmax _
        rw [← heN, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc] at h1
        exact le_of_mul_le_mul_right h1 hρ)
      (fun m hm => by
        have h1 := hstrict m hm
        rw [← heN, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc] at h1
        exact lt_of_mul_lt_mul_right h1 hρ.le)
    refine (hfin.insert a).subset fun t ht => ?_
    obtain ⟨hb, hst⟩ := ht
    by_cases hta : t = a
    · exact Set.mem_insert_iff.2 (Or.inl hta)
    refine Set.mem_insert_of_mem _ ⟨hb, ?_⟩
    have hse : Summable (fun m => e m * t ^ m) := spreadA_summable e het hb
    have hc0 : a * e 0 = -(c 0) := by
      have h1 : HasSum (fun n => c (n+1) * a ^ (n+1)) (-(c 0)) := by simpa using (hasSum_nat_add_iff' 1).2 hsa
      rw [← h1.tsum_eq]; simp only [e]; rw [← tsum_mul_left]
      refine tsum_congr fun k => ?_
      simp only [u]; rw [show 0 + 1 + k = k + 1 by omega]; ring
    have hA := hse.hasSum.mul_left t
    have hB : HasSum (fun n => a * (e (n+1) * t ^ (n+1))) (a * (∑' m, e m * t ^ m) + c 0) := by
      have h2 := (hasSum_nat_add_iff' 1).2 (hse.hasSum.mul_left a)
      simpa [hc0, sub_neg_eq_add] using h2
    have hC : HasSum (fun n => c (n+1) * t ^ (n+1)) (t * (∑' m, e m * t ^ m) - (a * (∑' m, e m * t ^ m) + c 0)) :=
      (hA.sub hB).congr_fun fun n => by rw [hrec n]; ring
    have hD : HasSum (fun n => c (n+1) * t ^ (n+1)) (-(c 0)) := by simpa using (hasSum_nat_add_iff' 1).2 hst
    have hE := hC.unique hD
    have hF : (t - a) * (∑' m, e m * t ^ m) = 0 := by linear_combination hE
    have hG := (mul_eq_zero.1 hF).resolve_left (sub_ne_zero.2 hta)
    simpa [hG] using hse.hasSum

theorem spreadA_strassmann {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜] [CompleteSpace 𝕜]
    (c : ℕ → 𝕜) {ρ : ℝ} (hρ : 0 < ρ) (hc : Tendsto (fun n => ‖c n‖ * ρ ^ n) atTop (𝓝 0)) (S : Set 𝕜)
    (hS : S.Infinite) (hSb : S ⊆ Metric.closedBall 0 ρ) (hz : ∀ t ∈ S, HasSum (fun n => c n * t ^ n) 0) :
    ∀ n, c n = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨n₁, hn₁⟩ := hne
  let u : ℕ → ℝ := fun n => ‖c n‖ * ρ ^ n
  have hpos : 0 < u n₁ := mul_pos (norm_pos_iff.2 hn₁) (pow_pos hρ _)
  have hF : {n | u n₁ ≤ u n}.Finite := by
    have h := hc.eventually (Iio_mem_nhds hpos)
    rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite] at h
    exact h.subset fun n hn => not_lt.2 hn
  have hFn : hF.toFinset.Nonempty := ⟨n₁, by simp⟩
  obtain ⟨n₂, hn₂, hmax⟩ := hF.toFinset.exists_max_image u hFn
  have hG : (hF.toFinset.filter fun n => u n₂ ≤ u n).Nonempty := ⟨n₂, Finset.mem_filter.2 ⟨hn₂, le_rfl⟩⟩
  let N := (hF.toFinset.filter fun n => u n₂ ≤ u n).max' hG
  have hN := Finset.mem_filter.1 ((hF.toFinset.filter fun n => u n₂ ≤ u n).max'_mem hG)
  have hN' : u n₁ ≤ u n₂ := by simpa using hn₂
  have hle : ∀ n, u n ≤ u N := fun n => by
    by_cases h : u n₁ ≤ u n
    · exact (hmax n (by simpa using h)).trans hN.2
    · exact (not_le.1 h).le.trans (hN'.trans hN.2)
  have hlt : ∀ n, N < n → u n < u N := fun n hn => by
    refine lt_of_le_of_ne (hle n) fun he => ?_
    have h2 : u n₂ ≤ u n := he ▸ hN.2
    exact absurd (Finset.le_max' _ n (Finset.mem_filter.2 ⟨by simpa using hN'.trans h2, h2⟩)) (not_le.2 hn)
  have hcN : c N ≠ 0 := fun h => by
    have := hpos.trans_le (hle n₁); simp [u, h] at this
  exact hS ((spreadA_strassmann_aux hρ N c hc hcN hle hlt).subset fun t ht =>
    ⟨by simpa [dist_zero_right] using hSb ht, hz t ht⟩)

theorem spreadA_box {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsUltrametricDist 𝕜] [CompleteSpace 𝕜] {s : ℕ}
    (c : (Fin s → ℕ) → 𝕜) {ρ : ℝ} (hρ : 0 < ρ) (hc : Tendsto (fun k => ‖c k‖ * ρ ^ (∑ i, k i)) cofinite (𝓝 0))
    (S : Fin s → Set 𝕜) (hS : ∀ i, (S i).Infinite) (hSb : ∀ i, S i ⊆ Metric.closedBall 0 ρ)
    (hz : ∀ t : Fin s → 𝕜, (∀ i, t i ∈ S i) → HasSum (fun k => c k * ∏ i, t i ^ k i) 0) :
    ∀ k, c k = 0 := by
  induction s with
  | zero =>
    intro k
    have h : HasSum (fun k => c k * ∏ i, (Fin.elim0 i : 𝕜) ^ k i) 0 := hz (fun i => i.elim0) (fun i => i.elim0)
    have h2 := hasSum_unique (fun k => c k * ∏ i, (Fin.elim0 i : 𝕜) ^ k i)
    have := h.unique h2
    simp at this
    exact (congrArg c (Subsingleton.elim k _)).trans this.symm
  | succ s ih =>
    intro k
    let E : ℕ × (Fin s → ℕ) ≃ (Fin (s+1) → ℕ) := Fin.consEquiv (fun _ => ℕ)
    have hcE : Tendsto (fun q : ℕ × (Fin s → ℕ) => ‖c (Fin.cons q.1 q.2)‖ * ρ ^ (q.1 + ∑ i, q.2 i)) cofinite (𝓝 0) :=
      (hc.comp E.injective.tendsto_cofinite).congr fun q => by simp [E, Fin.consEquiv, Fin.sum_univ_succ]
    have hstep : ∀ n, Tendsto (fun l => ‖c (Fin.cons n l)‖ * ρ ^ (∑ i, l i)) cofinite (𝓝 0) := by
      intro n
      have h := (hcE.comp (Prod.mk_right_injective n).tendsto_cofinite).div_const (ρ ^ n)
      simp only [zero_div] at h
      exact h.congr fun l => by simp [pow_add]; field_simp
    rw [← Fin.cons_self_tail k]
    refine ih (fun l => c (Fin.cons (k 0) l)) (hstep _) (fun i => S i.succ) (fun i => hS _) (fun i => hSb _) ?_ _
    intro t ht
    have htb : ∀ i, ‖t i‖ ≤ ρ := fun i => by simpa [dist_zero_right] using hSb _ (ht i)
    let g : ℕ → (Fin s → ℕ) → 𝕜 := fun n l => c (Fin.cons n l) * ∏ i, t i ^ l i
    have hgb : ∀ n l, ‖g n l‖ ≤ ‖c (Fin.cons n l)‖ * ρ ^ (∑ i, l i) := by
      intro n l
      simp only [g, norm_mul, norm_prod, norm_pow]
      rw [← Finset.prod_pow_eq_pow_sum]
      gcongr
      exact htb _
    have hgs : ∀ n, Summable (g n) := fun n =>
      NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (hgb n) (hstep n))
    have hg0 : Tendsto (fun n => ‖∑' l, g n l‖ * ρ ^ n) atTop (𝓝 0) := by
      rw [NormedAddGroup.tendsto_nhds_zero]
      intro η hη
      have hfin := (hcE.eventually (Iio_mem_nhds (half_pos hη)))
      rw [Filter.eventually_cofinite] at hfin
      obtain ⟨n₀, hn₀⟩ := (hfin.image Prod.fst).bddAbove
      filter_upwards [eventually_gt_atTop n₀] with n hn
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_pos hρ n).le)]
      have h1 : ‖∑' l, g n l‖ ≤ η / 2 / ρ ^ n := by
        refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg (half_pos hη).le (pow_pos hρ n).le) fun l => ?_
        rw [le_div_iff₀ (pow_pos hρ n)]
        have h2 : ‖c (Fin.cons n l)‖ * ρ ^ (n + ∑ i, l i) < η / 2 := by
          by_contra hh
          exact absurd (hn₀ ⟨(n, l), hh, rfl⟩) (not_le.2 hn)
        refine (mul_le_mul_of_nonneg_right (hgb n l) (pow_pos hρ n).le).trans ?_
        rw [mul_assoc, ← pow_add, add_comm (∑ i, l i) n]
        exact h2.le
      rw [le_div_iff₀ (pow_pos hρ n)] at h1
      linarith
    have hzero := spreadA_strassmann (fun n => ∑' l, g n l) hρ hg0 (S 0) (hS 0) (hSb 0) (fun t₀ ht₀ => by
      have h := hz (Fin.cons t₀ t) (fun i => Fin.cases (by simpa using ht₀) (fun i => by simpa using ht i) i)
      have h' : HasSum (fun q : ℕ × (Fin s → ℕ) => g q.1 q.2 * t₀ ^ q.1) 0 :=
        ((E.hasSum_iff).2 h).congr_fun fun q => by
          simp [E, g, Fin.consEquiv, Fin.prod_univ_succ]; ring
      exact h'.prod_fiberwise fun n => (hgs n).hasSum.mul_right (t₀ ^ n))
    have := (hgs (k 0)).hasSum
    rwa [hzero (k 0)] at this

end ArtinAllFieldsProofs.RetractionTameTwist

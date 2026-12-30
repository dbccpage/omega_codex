import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SeriesGrowth.BoundedFamilies
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open Filter
section
variable {I C D : Type} [NormedField C] [NormedField D] {𝒰 : Ultrafilter I} {l : (I → C) → D}
theorem tendsto_norm_sub_of_li (H : IsStandardPartMap 𝒰 l) {a b : I → C} (ha : Fn 𝒰 a) (hb : Fn 𝒰 b) :
    Tendsto (fun i => ‖a i - b i‖) 𝒰 (nhds ‖l a - l b‖) := by
  have h2 : l (a - b) = l a - l b := map_sub H.hom ⟨a, ha⟩ ⟨b, hb⟩
  rw [← h2]
  exact H.nrm (a - b) ((fnR C 𝒰).sub_mem ha hb)
theorem exists_norm_sub_eq_of_approx (H : IsStandardPartMap 𝒰 l) {ν : I → ℕ} (hν : Tendsto ν 𝒰 atTop) (b : ℕ → D) (r : ℕ → ℝ)
    (h : ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ y, ∀ n < N, |‖y - b n‖ - r n| < ε) : ∃ y, ∀ n, ‖y - b n‖ = r n := by
  classical
  choose s hs hs' using H.sur
  choose y hy using fun N : ℕ => h N (1 / ((N : ℝ) + 1)) Nat.one_div_pos_of_nat
  let P : I → ℕ → Prop := fun i N => ∀ n < N, |‖s (y N) i - s (b n) i‖ - r n| < 1 / ((N : ℝ) + 1)
  have hP : ∀ N, ∀ᶠ i in 𝒰, P i N := by
    intro N
    have : ∀ n ∈ Finset.range N, ∀ᶠ i in 𝒰, |‖s (y N) i - s (b n) i‖ - r n| < 1 / ((N : ℝ) + 1) := by
      intro n hn
      have h1 := ((tendsto_norm_sub_of_li H (hs (y N)) (hs (b n))).sub_const (r n)).abs
      rw [hs', hs'] at h1
      exact h1.eventually (gt_mem_nhds (hy N n (Finset.mem_range.1 hn)))
    exact ((eventually_all_finset _).2 this).mono fun i hi n hn => hi n (Finset.mem_range.2 hn)
  let M : I → ℕ := fun i => Nat.findGreatest (P i) (ν i)
  have hM : ∀ i, P i (M i) := fun i =>
    Nat.findGreatest_spec (P := P i) (m := 0) (Nat.zero_le _) fun n hn => absurd hn (Nat.not_lt_zero _)
  have hM' : Tendsto M 𝒰 atTop := tendsto_atTop.2 fun N =>
    ((hP N).and (tendsto_atTop.1 hν N)).mono fun i hi => Nat.le_findGreatest hi.2 hi.1
  let z : I → C := fun i => s (y (M i)) i
  have hz : ∀ n, Tendsto (fun i => ‖z i - s (b n) i‖) 𝒰 (nhds (r n)) := by
    intro n
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hM')
    exact (tendsto_atTop.1 hM' (n + 1)).mono fun i hi => (hM i n hi).le
  have hF : Fn 𝒰 z := by
    have h1 : Fn 𝒰 (z - s (b 0)) := ⟨r 0 + 1, ((hz 0).eventually (gt_mem_nhds (lt_add_one _))).mono fun i hi => hi.le⟩
    have h2 := (fnR C 𝒰).add_mem h1 (hs (b 0))
    rwa [sub_add_cancel] at h2
  refine ⟨l z, fun n => ?_⟩
  have h1 := tendsto_norm_sub_of_li H hF (hs (b n))
  rw [hs'] at h1
  exact tendsto_nhds_unique h1 (hz n)
theorem completeSpace_of_li (H : IsStandardPartMap 𝒰 l) {ν : I → ℕ} (hν : Tendsto ν 𝒰 atTop) : CompleteSpace D := by
  refine Metric.complete_of_cauchySeq_tendsto fun b hb => ?_
  have h1 : ∀ n, ∃ r, Tendsto (fun m => ‖b m - b n‖) atTop (nhds r) := fun n =>
    cauchySeq_tendsto_of_complete
      ((uniformContinuous_norm.comp (uniformContinuous_id.sub uniformContinuous_const)).comp_cauchySeq hb)
  choose r hr using h1
  obtain ⟨y, hy⟩ := exists_norm_sub_eq_of_approx H hν b r fun N ε hε => by
    have : ∀ n ∈ Finset.range N, ∀ᶠ m in atTop, |‖b m - b n‖ - r n| < ε := fun n _ =>
      Metric.tendsto_nhds.1 (hr n) ε hε
    obtain ⟨m, hm⟩ := ((eventually_all_finset _).2 this).exists
    exact ⟨b m, fun n hn => hm n (Finset.mem_range.2 hn)⟩
  refine ⟨y, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hb (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_comm, dist_eq_norm, hy]
  refine lt_of_le_of_lt (le_of_tendsto (hr n) ?_) (half_lt_self hε)
  exact (eventually_ge_atTop N).mono fun m hm => by
    rw [← dist_eq_norm]; exact (hN m hm n hn).le
end
section
variable {D : Type} [NormedField D] [IsAlgClosed D]
theorem exists_abs_norm_sub_lt {x : D} (hx : 1 < ‖x‖) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) : ∃ y : D, |‖y‖ - r| < ε := by
  rcases hr.eq_or_lt with rfl | hr
  · exact ⟨0, by simpa using hε⟩
  have hδ : 0 < ε / r := div_pos hε hr
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ‖x‖ (show 1 < 1 + ε / r by linarith)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [pow_zero] at hm; linarith
    · exact h
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq x hm0
  have hw' : ‖w‖ ^ m = ‖x‖ := by rw [← norm_pow, hw]
  have h1 : 1 < ‖w‖ := by
    by_contra h
    have := pow_le_one₀ (n := m) (norm_nonneg w) (not_lt.1 h)
    linarith
  have h2 : ‖w‖ < 1 + ε / r := lt_of_pow_lt_pow_left₀ m (by linarith) (hw' ▸ hm)
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hr h1
  refine ⟨w ^ n, ?_⟩
  rw [norm_zpow, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hn1)]
  rw [zpow_add_one₀ (by linarith)] at hn2
  have h3 : r * (ε / r) = ε := by field_simp
  have h4 : ‖w‖ ^ n * (‖w‖ - 1) ≤ r * (ε / r) := mul_le_mul hn1 (by linarith) (by linarith) hr.le
  linarith
variable [IsUltrametricDist D]
omit [IsAlgClosed D] in
theorem norm_sub_eq_of_norm_lt {x y : D} (h : ‖y‖ < ‖x‖) : ‖x - y‖ = ‖x‖ := by
  rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg]; exact h.ne'), norm_neg, max_eq_left h.le]
theorem exists_norm_sub_eq_one_finset {k : Type} (T : Finset k) (c : k → D) (hc : ∀ a ∈ T, ‖c a‖ ≤ 1) : ∃ u : D, ∀ a ∈ T, ‖u - c a‖ = 1 := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hT
  · exact ⟨0, by simp⟩
  have hd : (∏ a ∈ T, (Polynomial.X - Polynomial.C (c a)) - Polynomial.C 1).degree ≠ 0 := by
    intro h
    have h1 := Polynomial.natDegree_eq_of_degree_eq_some (n := 0) h
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_finsetProd_X_sub_C_eq_card] at h1
    exact hT.card_ne_zero h1
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_root _ hd
  have hu' : ∏ a ∈ T, ‖u - c a‖ = 1 := by
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_prod, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hu
    rw [← norm_prod, hu, norm_one]
  have h1 : ‖u‖ ≤ 1 := by
    by_contra h
    rw [not_le] at h
    rw [Finset.prod_congr rfl fun a ha => norm_sub_eq_of_norm_lt ((hc a ha).trans_lt h), Finset.prod_const] at hu'
    exact (one_lt_pow₀ h hT.card_ne_zero).ne' hu'
  have h2 : ∀ a ∈ T, ‖u - c a‖ ≤ 1 := fun a ha => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by rw [norm_neg]; exact hc a ha))
  refine ⟨u, fun a ha => le_antisymm (h2 a ha) ?_⟩
  rw [← Finset.mul_prod_erase T _ ha] at hu'
  have h3 : ∏ b ∈ T.erase a, ‖u - c b‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun b hb => h2 b (Finset.mem_of_mem_erase hb)
  have := mul_le_mul_of_nonneg_left h3 (norm_nonneg (u - c a))
  linarith
theorem exists_norm_sub_eq_on_finset (hn : ∀ r : ℝ, 0 ≤ r → ∃ y : D, ‖y‖ = r) {k : Type} (g : k → D) (r : k → ℝ) (h0 : ∀ a, 0 ≤ r a)
    (h : ∀ a b, ‖g a - g b‖ ≤ max (r a) (r b) ∧ r a ≤ max ‖g a - g b‖ (r b)) (S : Finset k) : ∃ y, ∀ a ∈ S, ‖y - g a‖ = r a := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨0, by simp⟩
  obtain ⟨b, hb, hb'⟩ := S.exists_min_image r hS
  suffices ∃ y, ∀ a ∈ S, r a = r b → ‖y - g a‖ = r b by
    obtain ⟨y, hy⟩ := this
    refine ⟨y, fun a ha => ?_⟩
    rcases (hb' a ha).eq_or_lt with e | e
    · rw [hy a ha e.symm, e]
    · have h1 : ‖g a - g b‖ = r a := by
        refine le_antisymm ((h a b).1.trans (max_le le_rfl e.le)) ?_
        rcases le_max_iff.1 (h a b).2 with h2 | h2
        · exact h2
        · linarith
      have h2 : ‖(g a - g b) - (y - g b)‖ = ‖g a - g b‖ := norm_sub_eq_of_norm_lt (by rw [hy b hb rfl, h1]; exact e)
      rw [sub_sub_sub_cancel_right, h1, norm_sub_rev] at h2
      exact h2
  have h1 : ∀ a, r a = r b → ‖g a - g b‖ ≤ r b := fun a e => by simpa [e] using (h a b).1
  rcases (h0 b).eq_or_lt with e | e
  · refine ⟨g b, fun a _ ea => le_antisymm (by rw [norm_sub_rev]; exact h1 a ea) ?_⟩
    rw [← e]; exact norm_nonneg _
  obtain ⟨π, hπ⟩ := hn _ (h0 b)
  have hπ0 : π ≠ 0 := by rintro rfl; rw [norm_zero] at hπ; exact e.ne hπ
  obtain ⟨u, hu⟩ := exists_norm_sub_eq_one_finset (S.filter fun a => r a = r b) (fun a => (g a - g b) / π) fun a ha => by
    rw [norm_div, hπ, div_le_one e]; exact h1 a (Finset.mem_filter.1 ha).2
  refine ⟨g b + π * u, fun a ha ea => ?_⟩
  have h2 : g b + π * u - g a = π * (u - (g a - g b) / π) := by field_simp; ring
  rw [h2, norm_mul, hu a (Finset.mem_filter.2 ⟨ha, ea⟩), hπ, mul_one]
end
theorem unitDistancePoint_holds : UnitDistancePoint := by
  intro I C D _ _ _ _ _ _ 𝒰 l ν H hν
  refine ⟨completeSpace_of_li H hν, fun k _ g r h0 h => ?_⟩
  have hn : ∀ r : ℝ, 0 ≤ r → ∃ y : D, ‖y‖ = r := by
    intro r hr
    obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm C
    rw [← H.nrm_const x] at hx
    obtain ⟨y, hy⟩ := exists_norm_sub_eq_of_approx H hν (fun _ => 0) (fun _ => r) fun N ε hε => by
      obtain ⟨y, hy⟩ := exists_abs_norm_sub_lt hx hr hε
      exact ⟨y, fun _ _ => by rwa [sub_zero]⟩
    exact ⟨y, by simpa using hy 0⟩
  rcases isEmpty_or_nonempty k with hk | hk
  · exact ⟨0, fun a => isEmptyElim a⟩
  obtain ⟨e, he⟩ := exists_surjective_nat k
  obtain ⟨y, hy⟩ := exists_norm_sub_eq_of_approx H hν (g ∘ e) (r ∘ e) fun N ε hε => by
    obtain ⟨y, hy⟩ := exists_norm_sub_eq_on_finset hn (g ∘ e) (r ∘ e) (fun _ => h0 _) (fun _ _ => h _ _) (Finset.range N)
    exact ⟨y, fun n hn => by rw [hy n (Finset.mem_range.2 hn)]; simpa using hε⟩
  exact ⟨y, fun a => by obtain ⟨n, rfl⟩ := he a; exact hy n⟩
end ProPGrothendieck.SeriesGrowthTranscendence

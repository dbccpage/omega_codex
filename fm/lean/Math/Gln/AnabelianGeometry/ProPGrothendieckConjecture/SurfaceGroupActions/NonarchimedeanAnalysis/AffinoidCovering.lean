import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
section
variable {C : Type} [NormedField C] [IsUltrametricDist C]

private lemma cov_v (x y z : C) : ‖x - z‖ ≤ ‖x - y‖ ∨ ‖x - z‖ ≤ ‖y - z‖ := by
  have := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rw [sub_add_sub_cancel] at this
  exact le_max_iff.1 this

private lemma cov_u (x y z : C) : ‖x - y‖ ≤ ‖x - z‖ ∨ ‖x - y‖ ≤ ‖y - z‖ := by
  have := cov_v x z y
  rwa [norm_sub_rev z y] at this

private lemma cov_w (x y z : C) : ‖y - z‖ ≤ ‖x - y‖ ∨ ‖y - z‖ ≤ ‖x - z‖ := by
  have := cov_v y x z
  rwa [norm_sub_rev y x] at this

private lemma cov_glue {G : Set C → Prop} (hG : GluesAlongCircles G) (T : Finset C) (a c : C) (hc : c ≠ 0) (A Z : Set C) (hA : G A)
    (h1 : DiscLessResidueDiscs a c T ⊆ A) (h2 : ∀ s ∈ A, ∀ g ∈ T, ‖c‖ ≤ ‖s - g‖)
    (h3 : ∀ g ∈ T, ‖g - a‖ ≤ ‖c‖ → ∃ B, G B ∧ DiscLessResidueDiscs a c T ⊆ B ∧ Z ∩ ball g ‖c‖ ⊆ B) :
    G (A ∪ Z ∩ closedBall a ‖c‖) := by
  have key : ∀ F : Finset C, (∀ g ∈ F, g ∈ T ∧ ‖g - a‖ ≤ ‖c‖) → G (A ∪ Z ∩ {s | ∃ g ∈ F, ‖s - g‖ < ‖c‖}) := by
    intro F
    induction F using Finset.induction_on with
    | empty => intro _; simpa using hA
    | insert g F _ ih =>
      intro hF
      obtain ⟨hgT, hga⟩ := hF g (Finset.mem_insert_self _ _)
      obtain ⟨B, hB, hB1, hB2⟩ := h3 g hgT hga
      have h0 := ih fun x hx => hF x (Finset.mem_insert_of_mem hx)
      have h4 := hG.2.1 _ _ (Set.sdiff_subset (t := ball g ‖c‖)) h0
      have h5 : DiscLessResidueDiscs g c T ⊆ DiscLessResidueDiscs a c T := fun s hs => ⟨by
        have := hs.1
        rcases cov_v s g a with h | h <;> linarith, hs.2⟩
      have h6 := hG.2.2 _ B g c T hc h4 hB Set.disjoint_sdiff_left fun s hs =>
        ⟨⟨Or.inl (h1 (h5 hs)), by rw [mem_ball, dist_eq_norm, not_lt]; exact hs.2 g hgT⟩, hB1 (h5 hs)⟩
      refine hG.2.1 _ _ (fun s hs => ?_) h6
      by_cases hsg : s ∈ ball g ‖c‖
      · rcases hs with hs | hs
        · rw [mem_ball, dist_eq_norm] at hsg
          exact absurd (h2 s hs g hgT) (not_le.2 hsg)
        · exact Or.inr ⟨hB2 ⟨hs.1, hsg⟩, hsg⟩
      · refine Or.inl ⟨?_, hsg⟩
        rcases hs with hs | ⟨hs, x, hx, hsx⟩
        · exact Or.inl hs
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · exact absurd (by rwa [mem_ball, dist_eq_norm]) hsg
          · exact Or.inr ⟨hs, x, hx, hsx⟩
  refine hG.2.1 _ _ (fun s hs => ?_) (key (T.filter fun g => ‖g - a‖ ≤ ‖c‖) fun g hg => Finset.mem_filter.1 hg)
  rcases hs with hs | ⟨hs, hsa⟩
  · exact Or.inl hs
  rw [mem_closedBall, dist_eq_norm] at hsa
  by_cases h : ∀ g ∈ T, ‖c‖ ≤ ‖s - g‖
  · exact Or.inl (h1 ⟨hsa, h⟩)
  · push Not at h
    obtain ⟨g, hg, hsg⟩ := h
    refine Or.inr ⟨hs, g, Finset.mem_filter.2 ⟨hg, ?_⟩, hsg⟩
    rcases cov_w s g a with h | h <;> linarith

private def cutOutByBalls (T R : Finset C) (W : Set C) : Prop := ∀ t ∈ W, ∀ t' ∈ W, ∀ s,
  (∀ g ∈ T, ∀ r ∈ R, ‖t - g‖ ≤ ‖r‖ → ‖s - g‖ ≤ ‖r‖) → (∀ g ∈ T, ∀ r ∈ R, ‖r‖ ≤ ‖t' - g‖ → ‖r‖ ≤ ‖s - g‖) → s ∈ W

private lemma cov_ci {T : Finset C} {a c t s : C} (ht : t ∈ DiscLessResidueDiscs a c T) (hs : ‖s - a‖ ≤ ‖c‖) {g : C} (hg : g ∈ T) :
    ‖s - g‖ ≤ ‖t - g‖ := by
  have h1 := ht.1
  have h2 := ht.2 g hg
  rcases cov_v s t g with h | h
  · rcases cov_u s t a with h' | h' <;> linarith
  · exact h

private lemma cov_main {G : Set C → Prop} (hG : GluesAlongCircles G) (T R : Finset C) (Y : Set C) (hY : cutOutByBalls T R Y)
    (hne : ∀ a c : C, c ≠ 0 → (DiscLessResidueDiscs a c T).Nonempty) (hd : ∀ x y : C, ‖x‖ < ‖y‖ → ∃ z : C, ‖x‖ < ‖z‖ ∧ ‖z‖ < ‖y‖)
    (hR : ∀ f ∈ T, ∀ g ∈ T, f - g ∈ R) (hW : ∀ t ∈ Y, ∃ W, cutOutByBalls T R W ∧ G W ∧ t ∈ W) (n : ℕ) :
    ∀ a c : C, c ≠ 0 → (R.filter fun r => ‖r‖ < ‖c‖).card = n → DiscLessResidueDiscs a c T ⊆ Y → G (Y ∩ closedBall a ‖c‖) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a c hc hn hCY
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  obtain ⟨t0, ht0⟩ := hne a c hc
  have hCi : G (DiscLessResidueDiscs a c T) := by
    obtain ⟨W, hWs, hWG, hWt⟩ := hW t0 (hCY ht0)
    exact hG.2.1 _ _ (fun s hs => hWs t0 hWt t0 hWt s (fun g hg r _ h => (cov_ci ht0 hs.1 hg).trans h)
      fun g hg r _ h => h.trans (cov_ci hs ht0.1 hg)) hWG
  refine hG.2.1 _ _ Set.subset_union_right (cov_glue hG T a c hc _ Y hCi subset_rfl (fun s hs => hs.2) ?_)
  intro f hf hfa
  rcases (Y ∩ ball f ‖c‖).eq_empty_or_nonempty with he | ⟨y, hyY, hyf⟩
  · exact ⟨_, hCi, subset_rfl, by rw [he]; exact Set.empty_subset _⟩
  rw [mem_ball, dist_eq_norm] at hyf
  obtain ⟨e, he, hmax⟩ := (R.filter fun r => ‖r‖ < ‖c‖).exists_max_image (fun r => ‖r‖)
    ⟨f - f, Finset.mem_filter.2 ⟨hR f hf f hf, by simpa using hc⟩⟩
  obtain ⟨heR, hec⟩ := Finset.mem_filter.1 he
  have hm : ∀ r ∈ R, ‖r‖ ≤ ‖e‖ ∨ ‖c‖ ≤ ‖r‖ := fun r hr => by
    rcases lt_or_ge ‖r‖ ‖c‖ with h | h
    · exact Or.inl (hmax r (Finset.mem_filter.2 ⟨hr, h⟩))
    · exact Or.inr h
  set A : Set C := {s | (‖s - f‖ < ‖c‖ ∨ s ∈ DiscLessResidueDiscs a c T) ∧ ∀ g ∈ T, ‖e‖ ≤ ‖s - g‖} with hA
  have hAf : ∀ s ∈ A, ‖s - f‖ ≤ ‖c‖ := fun s hs => by
    rcases hs.1 with h | h
    · exact h.le
    · have := h.1
      rcases cov_u s f a with h | h <;> linarith
  have hann : ∀ s, ‖e‖ < ‖s - f‖ → ‖s - f‖ < ‖c‖ → ∀ g ∈ T, ‖s - f‖ ≤ ‖s - g‖ ∧ ‖f - g‖ ≤ ‖s - g‖ := by
    intro s h1 h2 g hg
    rcases hm _ (hR f hf g hg) with h | h
    · rcases cov_u s f g with h' | h' <;> constructor <;> linarith
    · rcases cov_w s f g with h' | h' <;> constructor <;> linarith
  have hannA : ∀ s, ‖e‖ < ‖s - f‖ → ‖s - f‖ < ‖c‖ → s ∈ A := fun s h1 h2 =>
    ⟨Or.inl h2, fun g hg => h1.le.trans (hann s h1 h2 g hg).1⟩
  have hdn : ∀ t, ‖t - f‖ < ‖c‖ → ∀ s ∈ A, ∀ g ∈ T, ∀ r ∈ R, ‖r‖ ≤ ‖t - g‖ → ‖r‖ ≤ ‖s - g‖ := by
    intro t ht s hs g hg r hr h
    have h1 := hs.2 g hg
    have h2 := hAf s hs
    rcases hm r hr with h3 | h3
    · linarith
    have h4 : ‖r‖ ≤ ‖f - g‖ := by rcases cov_v t f g with h' | h' <;> linarith
    rcases hs.1 with h5 | h5
    · rcases cov_w s f g with h' | h' <;> linarith
    · have := h5.2 g hg
      rcases cov_w s f g with h' | h' <;> linarith
  obtain ⟨z, hz1, hz2⟩ := hd e c hec
  have hz1' : ‖e‖ < ‖z + f - f‖ := by rwa [add_sub_cancel_right]
  have hz2' : ‖z + f - f‖ < ‖c‖ := by rwa [add_sub_cancel_right]
  generalize z + f = t at hz1' hz2'
  have hAW : ∀ W, cutOutByBalls T R W → t ∈ W → A ⊆ W := by
    intro W hWs ht s hs
    refine hWs t ht t ht s (fun g hg r hr h => ?_) (hdn t hz2' s hs)
    obtain ⟨h1, h2⟩ := hann t hz1' hz2' g hg
    have h3 := hAf s hs
    rcases hm r hr with h4 | h4
    · linarith
    · rcases cov_v s f g with h' | h' <;> linarith
  have htY : t ∈ Y := hY t0 (hCY ht0) y hyY t (fun g hg r _ h => (cov_ci ht0 (by
    rcases cov_v t f a with h' | h' <;> linarith) hg).trans h) (hdn y hyf t (hannA t hz1' hz2'))
  have hGA : G A := by
    obtain ⟨W, hWs, hWG, hWt⟩ := hW t htY
    exact hG.2.1 _ _ (hAW W hWs hWt) hWG
  have hCA : DiscLessResidueDiscs a c T ⊆ A := fun s hs => ⟨Or.inr hs, fun g hg => hec.le.trans (hs.2 g hg)⟩
  by_cases he0 : e = 0
  · refine ⟨A, hGA, hCA, fun s hs => ⟨Or.inl ?_, fun g _ => by rw [he0, norm_zero]; exact norm_nonneg _⟩⟩
    have := hs.2
    rwa [mem_ball, dist_eq_norm] at this
  have hCe : DiscLessResidueDiscs f e T ⊆ A := fun s hs => ⟨Or.inl (hs.1.trans_lt hec), hs.2⟩
  have hCeY : DiscLessResidueDiscs f e T ⊆ Y := hCe.trans (hAW Y hY htY)
  have hlt : (R.filter fun r => ‖r‖ < ‖e‖).card < n := by
    rw [← hn]
    refine Finset.card_lt_card ⟨fun r hr => ?_, fun h => ?_⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hr
      exact Finset.mem_filter.2 ⟨h1, h2.trans hec⟩
    · exact lt_irrefl _ (Finset.mem_filter.1 (h he)).2
  have hB := ih _ hlt f e he0 rfl hCeY
  refine ⟨_, cov_glue hG T f e he0 A Y hGA hCe (fun s hs => hs.2) fun g _ hg => ⟨_, hB,
    fun s hs => ⟨hCeY hs, by rw [mem_closedBall, dist_eq_norm]; exact hs.1⟩, fun s hs => ⟨hs.1, ?_⟩⟩,
    hCA.trans Set.subset_union_left, fun s hs => ?_⟩
  · have := hs.2
    rw [mem_ball, dist_eq_norm] at this
    rw [mem_closedBall, dist_eq_norm]
    rcases cov_v s g f with h' | h' <;> linarith
  · have := hs.2
    rw [mem_ball, dist_eq_norm] at this
    rcases lt_or_ge ‖e‖ ‖s - f‖ with h | h
    · exact Or.inl (hannA s h this)
    · exact Or.inr ⟨hs.1, by rwa [mem_closedBall, dist_eq_norm]⟩

omit [IsUltrametricDist C] in
private lemma cutOutByBalls_setOf_norm_sub_le {T R : Finset C} (P N : Finset (C × C)) (h : ∀ x ∈ P ∪ N, x.1 ∈ T ∧ x.2 ∈ R) :
    cutOutByBalls T R {t | (∀ x ∈ P, ‖t - x.1‖ ≤ ‖x.2‖) ∧ ∀ x ∈ N, ‖x.2‖ ≤ ‖t - x.1‖} := by
  intro t ht t' ht' s h1 h2
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨a, b⟩ := h x (Finset.mem_union_left _ hx)
    exact h1 _ a _ b (ht.1 x hx)
  · obtain ⟨a, b⟩ := h x (Finset.mem_union_right _ hx)
    exact h2 _ a _ b (ht'.2 x hx)

omit [IsUltrametricDist C] in
private lemma cov_dense [IsAlgClosed C] (w : C) (h0 : 0 < ‖w‖) (h1 : ‖w‖ < 1) (x y : C) (h : ‖x‖ < ‖y‖) :
    ∃ z : C, ‖x‖ < ‖z‖ ∧ ‖z‖ < ‖y‖ := by
  rcases (norm_nonneg x).eq_or_lt with hx | hx
  · refine ⟨w * y, ?_, ?_⟩ <;> rw [norm_mul] <;> nlinarith
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (x * y)
    have h2 : ‖x‖ * ‖y‖ = ‖z‖ * ‖z‖ := by rw [← norm_mul, hz, norm_mul]
    have h3 := norm_nonneg z
    refine ⟨z, ?_, ?_⟩ <;> by_contra h4 <;> nlinarith
end

theorem cov_holds : GaussNormOnDisc → GluingOverCover := by
  intro hGV p _ C _ _ _ _ _ hp G Y hG hY ⟨𝒴, h𝒴, hcov⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hd := cov_dense (p : C) (by rw [hp]; positivity) (by rw [hp]; exact inv_lt_one_of_one_lt₀ hp1)
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · exact hG.1
  have hch : ∀ W : Set C, ∃ P N : Finset (C × C), W ∈ 𝒴 →
      W = {t | (∀ x ∈ P, ‖t - x.1‖ ≤ ‖x.2‖) ∧ ∀ x ∈ N, ‖x.2‖ ≤ ‖t - x.1‖} := fun W => by
    by_cases h : W ∈ 𝒴
    · obtain ⟨P, N, -, -, e⟩ := (h𝒴 W h).1
      exact ⟨P, N, fun _ => e⟩
    · exact ⟨∅, ∅, fun h' => absurd h' h⟩
  choose P' N' hPN using hch
  obtain ⟨P, N, hP, hP0, hYe⟩ := hY
  set Q : Finset (C × C) := (P ∪ N) ∪ 𝒴.biUnion fun W => P' W ∪ N' W with hQ
  set T : Finset C := Q.image Prod.fst with hT
  set R : Finset C := Q.image Prod.snd ∪ Finset.image₂ (· - ·) T T with hR
  have hQm : ∀ x ∈ Q, x.1 ∈ T ∧ x.2 ∈ R := fun x hx =>
    ⟨Finset.mem_image_of_mem _ hx, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)⟩
  have hYs : cutOutByBalls T R Y := by
    rw [hYe]
    exact cutOutByBalls_setOf_norm_sub_le P N fun x hx => hQm x (Finset.mem_union_left _ hx)
  obtain ⟨x, hx, hmin⟩ := P.exists_min_image (fun x => ‖x.2‖) hP
  have hy' := hy
  rw [hYe] at hy'
  have := cov_main hG T R Y hYs (fun a c hc => ((hGV p C hp a c hc).1 T).1) hd
    (fun f hf g hg => Finset.mem_union_right _ (Finset.mem_image₂_of_mem hf hg)) (fun t ht => by
      obtain ⟨W, hW, htW⟩ := hcov t ht
      refine ⟨W, ?_, (h𝒴 W hW).2, htW⟩
      rw [hPN W hW]
      exact cutOutByBalls_setOf_norm_sub_le _ _ fun z hz => hQm z (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨W, hW, hz⟩)))
    _ x.1 x.2 (hP0 x hx) rfl (fun s hs => by
      rw [hYe]
      refine ⟨fun z hz => ?_, fun z hz => (hy'.2 z hz).trans (cov_ci hs (hy'.1 x hx)
        (hQm z (Finset.mem_union_left _ (Finset.mem_union_right _ hz))).1)⟩
      have h1 := hs.1
      have h2 := hy'.1 x hx
      have h3 := hy'.1 z hz
      have h4 := hmin z hz
      rcases cov_v s y z.1 with h | h
      · rcases cov_u s y x.1 with h' | h' <;> linarith
      · linarith)
  refine hG.2.1 _ _ (fun s hs => Set.mem_inter hs ?_) this
  rw [hYe] at hs
  rw [mem_closedBall, dist_eq_norm]
  exact hs.1 x hx
end ProPGrothendieck.SurfaceActionLimitTower.A

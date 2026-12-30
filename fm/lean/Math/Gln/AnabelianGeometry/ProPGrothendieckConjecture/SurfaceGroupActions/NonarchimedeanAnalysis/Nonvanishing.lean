import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.ResidueClassEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.GaussNormProducts

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
def nzG (C : Type) [NormedField C] : Prop := ∀ (a c : C), c ≠ 0 → (∀ F, (DiscLessResidueDiscs a c F).Nonempty ∧ IsOpen (DiscLessResidueDiscs a c F)) ∧ ∀ r : RatFunc C, (∃ F, HasNoPoleOn r (DiscLessResidueDiscs a c F) ∧ ∀ t ∈ DiscLessResidueDiscs a c F, ‖ev r t‖ = gv r a ‖c‖) ∧
  (HasNoPoleOn r (ball a ‖c‖) → ∀ t ∈ ball a ‖c‖, ‖ev r t‖ ≤ gv r a ‖c‖) ∧ (∀ s, gv (r - s) a ‖c‖ < gv r a ‖c‖ → dg r (ball a ‖c‖) = dg s (ball a ‖c‖) ∧ dg r (closedBall a ‖c‖) = dg s (closedBall a ‖c‖)) ∧
  ∀ ρ, ‖c‖ < ρ → HasNoPoleOn r (ball a ρ \ closedBall a ‖c‖) → gv r a ‖c‖ * (ρ / ‖c‖) ^ dg r (closedBall a ‖c‖) ≤ gv r a ρ ∧ gv r a ρ ≤ gv r a ‖c‖ * (ρ / ‖c‖) ^ dg r (ball a ρ)
section
variable {C : Type} [NormedField C] {S W : Set C} {b : C → C} {a c c' : C} {δ : ℝ} {r s : RatFunc C} {x y : C × C} {N : Finset (C × C)}
def nzAp (S W : Set C) (b : C → C) (δ : ℝ) (r : RatFunc C) : Prop := HasNoPoleOn r W ∧ ∀ t ∈ W ∩ S, ‖b t - ev r t‖ ≤ δ
def nzIn (W : Set C) (a c : C) : Prop := c ≠ 0 ∧ ∃ F, DiscLessResidueDiscs a c F ⊆ W
def nzGood (S W : Set C) (b : C → C) (a : C) (ρ : ℝ) : Prop := ∃ δ > 0, ∀ r, nzAp S W b δ r → δ < gv r a ρ
theorem nz_mono {ε : ℝ} (h : nzAp S W b ε r) (l : ε ≤ δ) : nzAp S W b δ r := ⟨h.1, fun t m => (h.2 t m).trans l⟩
theorem nz_pt (g : nzG C) (d : Dense S) (i : nzIn W a c) (r s u : RatFunc C) :
    ∃ t ∈ W ∩ S, ‖ev r t‖ = gv r a ‖c‖ ∧ ‖ev s t‖ = gv s a ‖c‖ ∧ ‖ev u t‖ = gv u a ‖c‖ := by
  obtain ⟨c0, F, l⟩ := i
  obtain ⟨o, k⟩ := g a c c0
  obtain ⟨F1, -, e1⟩ := (k r).1
  obtain ⟨F2, -, e2⟩ := (k s).1
  obtain ⟨F3, -, e3⟩ := (k u).1
  obtain ⟨t, m, mS⟩ := d.inter_open_nonempty _ (o (F ∪ F1 ∪ F2 ∪ F3)).2 (o _).1
  have q : ∀ G, G ⊆ F ∪ F1 ∪ F2 ∪ F3 → t ∈ DiscLessResidueDiscs a c G := fun G h => ⟨m.1, fun f hf => m.2 f (h hf)⟩
  exact ⟨t, ⟨l (q _ fun f h => by simp [h]), mS⟩, e1 t (q _ fun f h => by simp [h]), e2 t (q _ fun f h => by simp [h]), e3 t (q _ fun f h => by simp [h])⟩
variable [IsUltrametricDist C]
theorem nz_sub (hr : nzAp S W b δ r) (hs : nzAp S W b δ s) : ∀ t ∈ W ∩ S, ‖ev (r - s) t‖ ≤ δ := fun t m => by
  rw [ev_sub (hr.1 t m.1) (hs.1 t m.1)]
  exact (norm_sub_le_max_norm_sub _ (b t) _).trans (max_le (by rw [norm_sub_rev]; exact hr.2 t m) (hs.2 t m))
theorem nz_cmp (g : nzG C) (d : Dense S) (i : nzIn W a c) (hr : nzAp S W b δ r) (hs : nzAp S W b δ s) (l : δ < gv r a ‖c‖) :
    δ < gv s a ‖c‖ ∧ dg r (ball a ‖c‖) = dg s (ball a ‖c‖) ∧ dg r (closedBall a ‖c‖) = dg s (closedBall a ‖c‖) := by
  obtain ⟨t, m, e1, e2, e3⟩ := nz_pt g d i r s (r - s)
  have k := nz_sub hr hs t m
  refine ⟨?_, ((g a c i.1).2 r).2.2.1 s (by rw [← e3]; exact k.trans_lt l)⟩
  rw [ev_sub (hr.1 t m.1) (hs.1 t m.1)] at k
  have := norm_sub_le_max_norm_sub (ev r t) (ev s t) 0
  rw [sub_zero, sub_zero, e1, e2] at this
  by_contra o
  exact absurd (l.trans_le (this.trans (max_le k (not_lt.1 o)))) (lt_irrefl _)
theorem nz_one (g : nzG C) (d : Dense S) (i : nzIn W a c) (p : 0 < δ) (hr : nzAp S W b δ r) (l : δ < gv r a ‖c‖) : nzGood S W b a ‖c‖ :=
  ⟨δ, p, fun _ hs => (nz_cmp g d i hr hs l).1⟩
theorem nz_step (g : nzG C) (d : Dense S) (A : ∀ ε > 0, ∃ r, nzAp S W b ε r) (i : nzIn W a c) (j : nzIn W a c') (l : ‖c‖ < ‖c'‖)
    (u : ball a ‖c'‖ \ closedBall a ‖c‖ ⊆ W) : nzGood S W b a ‖c‖ ↔ nzGood S W b a ‖c'‖ := by
  have q0 : 0 < ‖c'‖ / ‖c‖ := div_pos (norm_pos_iff.2 j.1) (norm_pos_iff.2 i.1)
  constructor
  · rintro ⟨δ, p, h⟩
    obtain ⟨s, hs⟩ := A δ p
    have q := zpow_pos q0 (dg s (closedBall a ‖c‖))
    have e := lt_min p (mul_pos p q)
    obtain ⟨r, hr⟩ := A _ e
    have h1 := nz_mono hr (min_le_left _ _)
    have k := (((g a c i.1).2 r).2.2.2 _ l (hasNoPoleOn_mono hr.1 u)).1
    rw [(nz_cmp g d i h1 hs (h r h1)).2.2] at k
    exact nz_one g d j e hr ((min_le_right _ _).trans_lt ((mul_lt_mul_of_pos_right (h r h1) q).trans_le k))
  · rintro ⟨δ, p, h⟩
    obtain ⟨s, hs⟩ := A δ p
    have q := zpow_pos q0 (dg s (ball a ‖c'‖))
    have e := lt_min p (div_pos p q)
    obtain ⟨r, hr⟩ := A _ e
    have h1 := nz_mono hr (min_le_left _ _)
    have k := (((g a c i.1).2 r).2.2.2 _ l (hasNoPoleOn_mono hr.1 u)).2
    rw [(nz_cmp g d j h1 hs (h r h1)).2.1] at k
    exact nz_one g d i e hr ((min_le_right _ _).trans_lt ((div_lt_iff₀ q).2 ((h r h1).trans_le k)))
omit [IsUltrametricDist C] in
theorem nz_mem (h : IsDiscLessDisjointBalls W x N) (t : C) : t ∈ W ↔ ‖t - x.1‖ ≤ ‖x.2‖ ∧ ∀ z ∈ N, ‖z.2‖ ≤ ‖t - z.1‖ := by
  rw [h.2.1]; simp only [Set.mem_sdiff, mem_closedBall_iff_norm, Set.mem_iUnion, mem_ball_iff_norm, not_exists, not_lt]
omit [IsUltrametricDist C] in
theorem norm_fst_sub_le_norm_snd_of_nf (h : IsDiscLessDisjointBalls W x N) (m : y ∈ N) : ‖y.1 - x.1‖ ≤ ‖x.2‖ :=
  mem_closedBall_iff_norm.1 ((h.2.2 y m).2.1 (mem_closedBall_self (norm_nonneg _)))
theorem nz_rad (h : IsDiscLessDisjointBalls W x N) (m : y ∈ N) : ‖y.2‖ ≤ ‖x.2‖ := by
  have := mem_closedBall_iff_norm.1 ((h.2.2 y m).2.1 (show y.1 + y.2 ∈ _ by simp))
  have k := norm_sub_le_max_norm_sub (y.1 + y.2) x.1 y.1
  rw [add_sub_cancel_left, norm_sub_rev x.1] at k
  exact k.trans (max_le this (norm_fst_sub_le_norm_snd_of_nf h m))
omit [IsUltrametricDist C] in
theorem nz_far (h : IsDiscLessDisjointBalls W x N) (m : y ∈ N) {z : C × C} (n : z ∈ N) (e : z ≠ y) : ‖z.2‖ ≤ ‖y.1 - z.1‖ := by
  have := Set.disjoint_left.1 ((h.2.2 y m).2.2 z n e) (mem_ball_self (norm_pos_iff.2 (h.2.2 y m).1))
  rwa [mem_ball_iff_norm, not_lt] at this
theorem nz_in (h : IsDiscLessDisjointBalls W x N) (m : y ∈ N) (l : ‖y.2‖ ≤ ‖c‖) (u : ‖c‖ ≤ ‖x.2‖) : nzIn W y.1 c := by
  refine ⟨norm_pos_iff.1 ((norm_pos_iff.2 (h.2.2 y m).1).trans_le l), N.image Prod.fst, fun t k => (nz_mem h t).2 ⟨?_, fun z n => ?_⟩⟩
  · exact (norm_sub_le_max_norm_sub t y.1 _).trans (max_le (k.1.trans u) (norm_fst_sub_le_norm_snd_of_nf h m))
  · have q := k.2 _ (Finset.mem_image_of_mem _ n)
    by_cases e : z = y
    · subst e; exact l.trans q
    · exact (nz_far h m n e).trans ((norm_sub_le_max_norm_sub _ t _).trans (max_le (by rw [norm_sub_rev]; exact k.1.trans q) le_rfl))
theorem nz_in' (h : IsDiscLessDisjointBalls W x N) (m : y ∈ insert x N) : nzIn W y.1 y.2 := by
  rcases Finset.mem_insert.1 m with rfl | m
  · exact ⟨h.1, N.image Prod.fst, fun t k => (nz_mem h t).2 ⟨k.1, fun z n => (nz_rad h n).trans (k.2 _ (Finset.mem_image_of_mem _ n))⟩⟩
  · exact nz_in h m le_rfl (nz_rad h m)
theorem nz_ann (h : IsDiscLessDisjointBalls W x N) (m : y ∈ N) (l : ‖y.2‖ ≤ ‖c‖) (u : ‖c'‖ ≤ ‖x.2‖) (k : ∀ z ∈ N, ‖c‖ < ‖z.1 - y.1‖ → ‖c'‖ ≤ ‖z.1 - y.1‖) :
    ball y.1 ‖c'‖ \ closedBall y.1 ‖c‖ ⊆ W := by
  rintro t ⟨t1, t2⟩
  rw [mem_ball_iff_norm] at t1
  rw [mem_closedBall_iff_norm, not_le] at t2
  refine (nz_mem h t).2 ⟨(norm_sub_le_max_norm_sub t y.1 _).trans (max_le (t1.le.trans u) (norm_fst_sub_le_norm_snd_of_nf h m)), fun z n => ?_⟩
  by_cases e : z = y
  · subst e; exact l.trans t2.le
  by_contra o
  have f := (not_le.1 o).trans_le (nz_far h m n e)
  have k1 := norm_sub_le_max_norm_sub t z.1 y.1
  have k2 := norm_sub_le_max_norm_sub y.1 t z.1
  rw [norm_sub_rev y.1 z.1] at f k2
  rw [max_eq_right f.le] at k1
  rw [norm_sub_rev y.1 t] at k2
  have := k z n (t2.trans_le k1)
  exact absurd (k2.trans_lt (max_lt (t1.trans_le this) f)) (lt_irrefl _)
theorem nz_walk (g : nzG C) (d : Dense S) (A : ∀ ε > 0, ∃ r, nzAp S W b ε r) (h : IsDiscLessDisjointBalls W x N) (m : y ∈ N) (n : ℕ) :
    ∀ c : C, ‖y.2‖ ≤ ‖c‖ → ‖c‖ ≤ ‖x.2‖ → (N.filter fun z => ‖c‖ < ‖z.1 - y.1‖).card = n → (nzGood S W b y.1 ‖c‖ ↔ nzGood S W b y.1 ‖x.2‖) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c l u e
  rcases (N.filter fun z => ‖c‖ < ‖z.1 - y.1‖).eq_empty_or_nonempty with o | o
  · rcases u.eq_or_lt with q | q
    · rw [q]
    · exact nz_step g d A (nz_in h m l u) (nz_in h m (l.trans u) le_rfl) q (nz_ann h m l le_rfl fun z k f =>
        absurd (Finset.mem_filter.2 ⟨k, f⟩ : z ∈ N.filter fun z => ‖c‖ < ‖z.1 - y.1‖) (by rw [o]; simp))
  · obtain ⟨z, k, mn⟩ := Finset.exists_min_image _ (fun z : C × C => ‖z.1 - y.1‖) o
    obtain ⟨k1, k2⟩ := Finset.mem_filter.1 k
    have u' : ‖z.1 - y.1‖ ≤ ‖x.2‖ := (norm_sub_le_max_norm_sub _ x.1 _).trans (max_le (norm_fst_sub_le_norm_snd_of_nf h k1) (by rw [norm_sub_rev]; exact norm_fst_sub_le_norm_snd_of_nf h m))
    refine (nz_step g d A (nz_in h m l u) (nz_in h m (l.trans k2.le) u') k2 (nz_ann h m l u' fun w j f => mn w (Finset.mem_filter.2 ⟨j, f⟩))).trans
      (ih _ ?_ _ (l.trans k2.le) u' rfl)
    rw [← e]
    refine Finset.card_lt_card ⟨fun w j => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 j).1, k2.trans (Finset.mem_filter.1 j).2⟩, fun j => ?_⟩
    exact lt_irrefl _ (Finset.mem_filter.1 (j k)).2
theorem nz_top (g : nzG C) (d : Dense S) (A : ∀ ε > 0, ∃ r, nzAp S W b ε r) (h : IsDiscLessDisjointBalls W x N) (m : y ∈ insert x N) :
    nzGood S W b y.1 ‖y.2‖ ↔ nzGood S W b x.1 ‖x.2‖ := by
  rcases Finset.mem_insert.1 m with rfl | m
  · rfl
  · rw [nz_walk g d A h m _ y.2 le_rfl (nz_rad h m) rfl]
    simp only [nzGood, gv, polyGaussNorm_center_congr _ (norm_fst_sub_le_norm_snd_of_nf h m)]
omit [IsUltrametricDist C] in
theorem nz_ex (a : IsBoundedApproximableOn b (W ∩ S)) (k : ∀ r, HasNoPoleOn r (W ∩ S) → IsNormBoundedOn (ev r) (W ∩ S) → HasNoPoleOn r W) : ∀ ε > 0, ∃ r, nzAp S W b ε r := fun ε p => by
  obtain ⟨r, n, e⟩ := a.2 ε p
  obtain ⟨M, hM⟩ := a.1
  refine ⟨r, k r n ⟨M + ε, fun t m => ?_⟩, e⟩
  have := norm_sub_norm_le (ev r t) (b t)
  rw [norm_sub_rev] at this
  linarith [e t m, hM t m]
omit [IsUltrametricDist C] in
theorem nz_unif (T : Finset (C × C)) (h : ∀ y ∈ T, nzGood S W b y.1 ‖y.2‖) : ∃ δ > 0, ∀ r, nzAp S W b δ r → ∀ y ∈ T, δ < gv r y.1 ‖y.2‖ := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert y T _ ih =>
    obtain ⟨δ, p, e⟩ := ih fun z m => h z (Finset.mem_insert_of_mem m)
    obtain ⟨ε, q, f⟩ := h y (Finset.mem_insert_self _ _)
    refine ⟨min δ ε, lt_min p q, fun r k z m => ?_⟩
    rcases Finset.mem_insert.1 m with rfl | m
    · exact (min_le_right _ _).trans_lt (f r (nz_mono k (min_le_right _ _)))
    · exact (min_le_left _ _).trans_lt (e r (nz_mono k (min_le_left _ _)) z m)
end
theorem nz_holds : GaussNormOnDisc → DiscDomainNormalFormMaximumPrinciple → NonzeroAnalyticApproximation := by
  intro gv' mx p _ C _ _ _ _ _ hp S W b x N d h a ⟨t, m, b0⟩
  have g : nzG C := gv' p C hp
  obtain ⟨-, -, mp, k⟩ := mx p C hp W (isClosedDiscsLessOpenDiscs_of_isDiscLessDisjointBalls h)
  have A := nz_ex a (k S d).1
  have top : nzGood S W b x.1 ‖x.2‖ := by
    by_contra o
    have q : 0 < ‖b t‖ / 3 := by have := norm_pos_iff.2 b0; positivity
    obtain ⟨r, hr⟩ := A _ q
    have := mp x N r _ h hr.1 (fun y n => not_lt.1 fun l => o ((nz_top g d A h n).1 (nz_one g d (nz_in' h n) q hr l))) t m.1
    have := norm_sub_norm_le (b t) (ev r t)
    linarith [hr.2 t m]
  obtain ⟨δ, q, e⟩ := nz_unif (insert x N) fun y n => (nz_top g d A h n).2 top
  exact ⟨δ, q, fun r n k => e r ⟨n, k⟩⟩
end ProPGrothendieck.SurfaceActionLimitTower.A

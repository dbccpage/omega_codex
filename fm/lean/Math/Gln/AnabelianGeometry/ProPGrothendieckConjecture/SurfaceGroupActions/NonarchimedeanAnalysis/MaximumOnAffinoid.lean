import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.AffinoidNormalForm

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
variable {C : Type} [NormedField C]

def gaussNormPropertiesOverField (C : Type) [NormedField C] : Prop := ∀ (a c : C), c ≠ 0 → (∀ F, (DiscLessResidueDiscs a c F).Nonempty ∧ IsOpen (DiscLessResidueDiscs a c F)) ∧ ∀ r : RatFunc C,
  (∃ F, HasNoPoleOn r (DiscLessResidueDiscs a c F) ∧ ∀ t ∈ DiscLessResidueDiscs a c F, ‖ev r t‖ = gv r a ‖c‖) ∧ (HasNoPoleOn r (ball a ‖c‖) → ∀ t ∈ ball a ‖c‖, ‖ev r t‖ ≤ gv r a ‖c‖)

def poleSplittingOverField (C : Type) [NormedField C] : Prop := ∀ (a c : C) (r : RatFunc C), c ≠ 0 →
  ∃ u : RatFunc C, HasNoPoleOn u (ball a ‖c‖)ᶜ ∧ HasNoPoleOn (r - u) (ball a ‖c‖) ∧ ∀ t ∉ ball a ‖c‖, ‖ev u t‖ ≤ gv r a ‖c‖

lemma gaussNormPropertiesOverField_of_gaussNormOnDisc (h : GaussNormOnDisc) : ForallCompleteUltrametricFields fun C _ => gaussNormPropertiesOverField C := fun p _ C _ _ _ _ _ hp a c hc =>
  ⟨(h p C hp a c hc).1, fun r => ⟨((h p C hp a c hc).2 r).1, ((h p C hp a c hc).2 r).2.1⟩⟩

lemma discLessResidueDiscs_anti {a c : C} {F G : Finset C} (h : F ⊆ G) : DiscLessResidueDiscs a c G ⊆ DiscLessResidueDiscs a c F := fun _ ht => ⟨ht.1, fun f hf => ht.2 f (h hf)⟩

lemma ratGaussNorm_le_of_dense (hG : gaussNormPropertiesOverField C) {S : Set C} (hS : Dense S) {a c : C} (hc : c ≠ 0) {r : RatFunc C} {M : ℝ} (F : Finset C)
    (h : ∀ t ∈ DiscLessResidueDiscs a c F ∩ S, ‖ev r t‖ ≤ M) : gv r a ‖c‖ ≤ M := by
  obtain ⟨G, -, hg⟩ := ((hG a c hc).2 r).1
  obtain ⟨h1, h2⟩ := (hG a c hc).1 (F ∪ G)
  obtain ⟨t, ht, hs⟩ := hS.inter_open_nonempty _ h2 h1
  rw [← hg t (discLessResidueDiscs_anti Finset.subset_union_right ht)]
  exact h t ⟨discLessResidueDiscs_anti Finset.subset_union_left ht, hs⟩

variable [IsUltrametricDist C]

lemma ultrametric_norm_sub_le_of_le₆ {x y : C} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) : ‖x - y‖ ≤ M := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))

lemma ultrametric_norm_add_le_of_le₈ {x y : C} {M : ℝ} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) : ‖x + y‖ ≤ M :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

lemma ratGaussNorm_sub_le_of_le (hG : gaussNormPropertiesOverField C) {a c : C} (hc : c ≠ 0) {r u : RatFunc C} {M : ℝ} (F : Finset C) (hr : gv r a ‖c‖ ≤ M)
    (hp : HasNoPoleOn u (DiscLessResidueDiscs a c F)) (hu : ∀ t ∈ DiscLessResidueDiscs a c F, ‖ev u t‖ ≤ M) : gv (r - u) a ‖c‖ ≤ M := by
  obtain ⟨G, hn, hg⟩ := ((hG a c hc).2 r).1
  refine ratGaussNorm_le_of_dense hG dense_univ hc (F ∪ G) fun t ht => ?_
  have h1 := discLessResidueDiscs_anti Finset.subset_union_left ht.1
  have h2 := discLessResidueDiscs_anti Finset.subset_union_right ht.1
  rw [(ratFunc_denom_ne_zero_and_eval_sub (hn t h2) (hp t h1)).2]
  exact ultrametric_norm_sub_le_of_le₆ ((hg t h2).le.trans hr) (hu t h1)

lemma norm_eval_le_gaussNorm_on_closedBall (hG : gaussNormPropertiesOverField C) {a c : C} (hc : c ≠ 0) {r : RatFunc C} (hp : HasNoPoleOn r (closedBall a ‖c‖)) :
    ∀ t ∈ closedBall a ‖c‖, ‖ev r t‖ ≤ gv r a ‖c‖ := by
  intro t ht
  have hs : closedBall t ‖c‖ ⊆ closedBall a ‖c‖ := fun s hs => (dist_triangle_max s t a).trans (max_le hs ht)
  obtain ⟨G, -, hg⟩ := ((hG a c hc).2 r).1
  refine (((hG t c hc).2 r).2 (fun s h => hp s (hs (ball_subset_closedBall h))) t (mem_ball_self (norm_pos_iff.2 hc))).trans ?_
  refine ratGaussNorm_le_of_dense hG dense_univ hc G fun s h => (hg s ⟨?_, h.1.2⟩).le
  exact mem_closedBall_iff_norm.1 (hs (mem_closedBall_iff_norm.2 h.1.1))

lemma norm_eval_le_of_gaussNorm_le_on_affinoid (hG : gaussNormPropertiesOverField C) (hS : poleSplittingOverField C) {x : C × C} {M : ℝ} (N : Finset (C × C)) :
    ∀ W r, IsDiscLessDisjointBalls W x N → HasNoPoleOn r W → (∀ y ∈ insert x N, gv r y.1 ‖y.2‖ ≤ M) → ∀ t ∈ W, ‖ev r t‖ ≤ M := by
  induction N using Finset.induction_on with
  | empty =>
    rintro W r ⟨hx, rfl, -⟩ hp hM t ht
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Set.sdiff_empty] at hp ht
    exact (norm_eval_le_gaussNorm_on_closedBall hG hx hp t ht).trans (hM x (Finset.mem_insert_self _ _))
  | insert y N hy ih =>
    rintro W r ⟨hx, rfl, hN⟩ hp hM t ht
    obtain ⟨y0, yx, yd⟩ := hN y (Finset.mem_insert_self _ _)
    obtain ⟨u, u1, u2, u3⟩ := hS y.1 y.2 r y0
    have hMy := hM y (by simp)
    rw [Finset.set_biUnion_insert] at hp ht
    have hty : t ∉ ball y.1 ‖y.2‖ := fun h => ht.2 (Or.inl h)
    have h1 := ih _ (r - u) ⟨hx, rfl, fun z hz => ⟨(hN z (Finset.mem_insert_of_mem hz)).1, (hN z (Finset.mem_insert_of_mem hz)).2.1,
      fun w hw => (hN z (Finset.mem_insert_of_mem hz)).2.2 w (Finset.mem_insert_of_mem hw)⟩⟩ ?_ ?_ t ⟨ht.1, fun h => ht.2 (Or.inr h)⟩
    · rw [(ratFunc_denom_ne_zero_and_eval_sub (hp t ht) (u1 t hty)).2] at h1
      have := ultrametric_norm_add_le_of_le₈ h1 ((u3 t hty).trans hMy)
      rwa [sub_add_cancel] at this
    · intro s hs
      by_cases h : s ∈ ball y.1 ‖y.2‖
      · exact u2 s h
      · exact (ratFunc_denom_ne_zero_and_eval_sub (hp s ⟨hs.1, fun h' => h'.elim h hs.2⟩) (u1 s h)).1
    · intro z hz
      have key : z.2 ≠ 0 ∧ ∀ s ∈ DiscLessResidueDiscs z.1 z.2 {y.1}, s ∉ ball y.1 ‖y.2‖ := by
        rcases Finset.mem_insert.1 hz with rfl | hz
        · refine ⟨hx, fun s hs h => ?_⟩
          have a1 := mem_closedBall_iff_norm.1 (yx (mem_closedBall_self (norm_nonneg _)))
          have a2 := mem_closedBall_iff_norm.1 (yx (show y.1 + y.2 ∈ _ by simp))
          have a3 := ultrametric_norm_sub_le_of_le₆ a2 a1
          rw [show y.1 + y.2 - z.1 - (y.1 - z.1) = y.2 by ring] at a3
          have a4 := hs.2 y.1 (Finset.mem_singleton_self _)
          linarith [mem_ball_iff_norm.1 h]
        · have z0 := (hN z (Finset.mem_insert_of_mem hz)).1
          refine ⟨z0, fun s hs h => ?_⟩
          have a4 := hs.2 y.1 (Finset.mem_singleton_self _)
          have a5 := hs.1
          rw [← dist_eq_norm] at a4 a5
          rw [dist_comm] at a5
          refine Set.disjoint_left.1 (yd z (Finset.mem_insert_of_mem hz) (fun e => hy (e ▸ hz))) ?_ (mem_ball_self (norm_pos_iff.2 z0))
          exact (dist_triangle_max z.1 s y.1).trans_lt (max_lt ((a5.trans a4).trans_lt h) h)
      refine ratGaussNorm_sub_le_of_le hG key.1 {y.1} (hM z ?_) (fun s hs => u1 s (key.2 s hs)) fun s hs => (u3 s (key.2 s hs)).trans hMy
      exact Finset.insert_subset_insert _ (Finset.subset_insert _ _) hz

end ProPGrothendieck.SurfaceActionLimitTower.A

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Lines

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical
variable {C : Type} [NormedField C]

lemma ratFunc_eval_def (r : RatFunc C) (t : C) : ev r t = r.num.eval t / r.denom.eval t := by
  rfl

lemma ratFunc_denom_ne_zero_and_eval_add {r s : RatFunc C} {t : C} (hr : r.denom.eval t ≠ 0) (hs : s.denom.eval t ≠ 0) :
    (r + s).denom.eval t ≠ 0 ∧ ev (r + s) t = ev r t + ev s t := by
  refine ⟨fun h => ?_, RatFunc.eval_add _ _ hr hs⟩
  have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd r s) h
  simp [hr, hs] at this

lemma ratFunc_denom_ne_zero_and_eval_mul {r s : RatFunc C} {t : C} (hr : r.denom.eval t ≠ 0) (hs : s.denom.eval t ≠ 0) :
    (r * s).denom.eval t ≠ 0 ∧ ev (r * s) t = ev r t * ev s t := by
  refine ⟨fun h => ?_, RatFunc.eval_mul _ _ hr hs⟩
  have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd r s) h
  simp [hr, hs] at this

lemma ratFunc_denom_ne_zero_and_eval_polynomial (f : C[X]) (t : C) :
    (algebraMap C[X] (RatFunc C) f).denom.eval t ≠ 0 ∧ ev (algebraMap C[X] (RatFunc C) f) t = f.eval t := by
  simp [ratFunc_eval_def]

lemma ratFunc_denom_ne_zero_and_eval_sub {r s : RatFunc C} {t : C} (hr : r.denom.eval t ≠ 0) (hs : s.denom.eval t ≠ 0) :
    (r - s).denom.eval t ≠ 0 ∧ ev (r - s) t = ev r t - ev s t := by
  have h1 := ratFunc_denom_ne_zero_and_eval_polynomial (-1 : C[X]) t
  have h2 := ratFunc_denom_ne_zero_and_eval_mul h1.1 hs
  have h3 := ratFunc_denom_ne_zero_and_eval_add hr h2.1
  have e : r - s = r + algebraMap C[X] (RatFunc C) (-1) * s := by simp [sub_eq_add_neg]
  rw [e, h3.2, h2.2, h1.2]
  exact ⟨h3.1, by simp [sub_eq_add_neg]⟩

lemma ratFunc_denom_ne_zero_and_eval_div (f g : C[X]) {t : C} (hg : g.eval t ≠ 0) :
    (algebraMap C[X] (RatFunc C) f / algebraMap C[X] (RatFunc C) g).denom.eval t ≠ 0 ∧
    ev (algebraMap C[X] (RatFunc C) f / algebraMap C[X] (RatFunc C) g) t = f.eval t / g.eval t := by
  have h : (algebraMap C[X] (RatFunc C) f / algebraMap C[X] (RatFunc C) g).denom.eval t ≠ 0 := fun h =>
    hg (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd f g) h)
  refine ⟨h, ?_⟩
  have g0 : g ≠ 0 := by rintro rfl; simp at hg
  have h2 := (ratFunc_denom_ne_zero_and_eval_mul h (ratFunc_denom_ne_zero_and_eval_polynomial g t).1).2
  rw [div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero g0), (ratFunc_denom_ne_zero_and_eval_polynomial g t).2, (ratFunc_denom_ne_zero_and_eval_polynomial f t).2] at h2
  rw [h2, mul_div_cancel_right₀ _ hg]

lemma ratFunc_denom_ne_zero_and_eval_inv {r : RatFunc C} {t : C} (h : ev r t ≠ 0) :
    r⁻¹.denom.eval t ≠ 0 ∧ ev r⁻¹ t = (ev r t)⁻¹ := by
  have hn : r.num.eval t ≠ 0 := fun e => h (by rw [ratFunc_eval_def, e, zero_div])
  have e : r⁻¹ = algebraMap C[X] (RatFunc C) r.denom / algebraMap C[X] (RatFunc C) r.num := by
    conv_lhs => rw [← RatFunc.num_div_denom r, inv_div]
  have := ratFunc_denom_ne_zero_and_eval_div r.denom r.num hn
  rw [← e] at this
  exact ⟨this.1, by rw [this.2, ratFunc_eval_def, inv_div]⟩

lemma hasNoPoleOn_and_norm_le_of_dense {W S : Set C} (hW : IsOpen W) (hS : Dense S) {r : RatFunc C} {M : ℝ} (hp : HasNoPoleOn r (W ∩ S))
    (hM : ∀ t ∈ W ∩ S, ‖ev r t‖ ≤ M) : HasNoPoleOn r W ∧ ∀ t ∈ W, ‖ev r t‖ ≤ M := by
  have hc : IsClosed {t : C | ‖r.num.eval t‖ ≤ M * ‖r.denom.eval t‖} :=
    isClosed_le r.num.continuous.norm (continuous_const.mul r.denom.continuous.norm)
  have h1 : W ∩ S ⊆ {t : C | ‖r.num.eval t‖ ≤ M * ‖r.denom.eval t‖} := fun t ht => by
    have := hM t ht
    rwa [ratFunc_eval_def, norm_div, div_le_iff₀ (norm_pos_iff.2 (hp t ht))] at this
  have h2 := (hS.open_subset_closure_inter hW).trans (closure_minimal h1 hc)
  have h3 : HasNoPoleOn r W := fun t ht h => by
    have h4 : ‖r.num.eval t‖ ≤ M * ‖r.denom.eval t‖ := h2 ht
    rw [h, norm_zero, mul_zero, norm_le_zero_iff] at h4
    obtain ⟨a, b, e⟩ := RatFunc.isCoprime_num_denom r
    have := congrArg (Polynomial.eval t) e
    simp [h, h4] at this
  refine ⟨h3, fun t ht => ?_⟩
  rw [ratFunc_eval_def, norm_div, div_le_iff₀ (norm_pos_iff.2 (h3 t ht))]
  exact h2 ht

lemma affinoid_an_add {A : Set C} {a b : C → C} (ha : IsBoundedApproximableOn a A) (hb : IsBoundedApproximableOn b A) : IsBoundedApproximableOn (a + b) A := by
  obtain ⟨⟨M, hM⟩, ha⟩ := ha
  obtain ⟨⟨N, hN⟩, hb⟩ := hb
  refine ⟨⟨M + N, fun t ht => (norm_add_le _ _).trans (add_le_add (hM t ht) (hN t ht))⟩, fun ε hε => ?_⟩
  obtain ⟨r, hr, hr'⟩ := ha (ε / 2) (by positivity)
  obtain ⟨s, hs, hs'⟩ := hb (ε / 2) (by positivity)
  refine ⟨r + s, fun t ht => (ratFunc_denom_ne_zero_and_eval_add (hr t ht) (hs t ht)).1, fun t ht => ?_⟩
  rw [(ratFunc_denom_ne_zero_and_eval_add (hr t ht) (hs t ht)).2, Pi.add_apply, add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith [hr' t ht, hs' t ht])

lemma affinoid_an_mul {A : Set C} {a b : C → C} (ha : IsBoundedApproximableOn a A) (hb : IsBoundedApproximableOn b A) : IsBoundedApproximableOn (a * b) A := by
  obtain ⟨⟨M, hM⟩, ha⟩ := ha
  obtain ⟨⟨N, hN⟩, hb⟩ := hb
  refine ⟨⟨M * N, fun t ht => ?_⟩, fun ε hε => ?_⟩
  · rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hM t ht) (hN t ht) (norm_nonneg _) ((norm_nonneg _).trans (hM t ht))
  have hK : 0 < |M| + |N| + 1 := by positivity
  set η := min 1 (ε / (|M| + |N| + 1)) with hη
  have η0 : 0 < η := lt_min one_pos (by positivity)
  have η1 : η ≤ 1 := min_le_left _ _
  have η2 : η * (|M| + |N| + 1) ≤ ε := (le_div_iff₀ hK).1 (min_le_right _ _)
  obtain ⟨r, hr, hr'⟩ := ha η η0
  obtain ⟨s, hs, hs'⟩ := hb η η0
  refine ⟨r * s, fun t ht => (ratFunc_denom_ne_zero_and_eval_mul (hr t ht) (hs t ht)).1, fun t ht => ?_⟩
  rw [(ratFunc_denom_ne_zero_and_eval_mul (hr t ht) (hs t ht)).2, Pi.mul_apply]
  have e : a t * b t - ev r t * ev s t = a t * (b t - ev s t) + (a t - ev r t) * b t - (a t - ev r t) * (b t - ev s t) := by ring
  have h1 : ‖a t‖ * ‖b t - ev s t‖ ≤ |M| * η :=
    mul_le_mul ((hM t ht).trans (le_abs_self M)) (hs' t ht) (norm_nonneg _) (abs_nonneg _)
  have h2 : ‖a t - ev r t‖ * ‖b t‖ ≤ η * |N| :=
    mul_le_mul (hr' t ht) ((hN t ht).trans (le_abs_self N)) (norm_nonneg _) η0.le
  have h3 : ‖a t - ev r t‖ * ‖b t - ev s t‖ ≤ η * 1 :=
    mul_le_mul (hr' t ht) ((hs' t ht).trans η1) (norm_nonneg _) η0.le
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  simp only [norm_mul]
  linarith

lemma affinoid_an_inv_of_norm_ge {A : Set C} {b : C → C} (hb : IsBoundedApproximableOn b A) {δ : ℝ} (hδ : 0 < δ) (h : ∀ t ∈ A, δ ≤ ‖b t‖) : IsBoundedApproximableOn b⁻¹ A := by
  refine ⟨⟨δ⁻¹, fun t ht => ?_⟩, fun ε hε => ?_⟩
  · rw [Pi.inv_apply, norm_inv]
    exact inv_anti₀ hδ (h t ht)
  obtain ⟨r, hr, hr'⟩ := hb.2 (min (δ / 2) (ε * (δ * (δ / 2)))) (lt_min (by positivity) (by positivity))
  have h1 : ∀ t ∈ A, δ / 2 ≤ ‖ev r t‖ := fun t ht => by
    have := norm_sub_norm_le (b t) (ev r t)
    linarith [hr' t ht, min_le_left (δ / 2) (ε * (δ * (δ / 2))), h t ht]
  have h2 : ∀ t ∈ A, ev r t ≠ 0 := fun t ht => norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (h1 t ht))
  refine ⟨r⁻¹, fun t ht => (ratFunc_denom_ne_zero_and_eval_inv (h2 t ht)).1, fun t ht => ?_⟩
  have h3 : b t ≠ 0 := norm_pos_iff.1 (hδ.trans_le (h t ht))
  rw [(ratFunc_denom_ne_zero_and_eval_inv (h2 t ht)).2, Pi.inv_apply, inv_sub_inv h3 (h2 t ht), norm_div, norm_sub_rev, norm_mul,
    div_le_iff₀ (mul_pos (norm_pos_iff.2 h3) (norm_pos_iff.2 (h2 t ht)))]
  refine ((hr' t ht).trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left ?_ hε.le)
  exact mul_le_mul (h t ht) (h1 t ht) (by positivity) (norm_nonneg _)

variable [IsUltrametricDist C]

lemma isClosedDiscsLessOpenDiscs_isClopen {W : Set C} (h : IsClosedDiscsLessOpenDiscs W) : IsClopen W := by
  obtain ⟨P, N, -, h0, rfl⟩ := h
  have e : {t : C | (∀ x ∈ P, ‖t - x.1‖ ≤ ‖x.2‖) ∧ ∀ x ∈ N, ‖x.2‖ ≤ ‖t - x.1‖} =
      (⋂ x ∈ P, closedBall x.1 ‖x.2‖) ∩ ⋂ x ∈ N, (ball x.1 ‖x.2‖)ᶜ := by
    ext t; simp [dist_eq_norm]
  rw [e]
  exact (isClopen_biInter_finset fun x hx => IsUltrametricDist.isClopen_closedBall _ (norm_ne_zero_iff.2 (h0 x hx))).inter
    (isClopen_biInter_finset fun x _ => (IsUltrametricDist.isClopen_ball _ _).compl)

lemma exists_isDiscLessDisjointBalls {W : Set C} (h : IsClosedDiscsLessOpenDiscs W) (hn : W.Nonempty) : ∃ x N, IsDiscLessDisjointBalls W x N := by
  obtain ⟨P, N, hP, h0, hW⟩ := h
  obtain ⟨t0, ht0⟩ := hn
  obtain ⟨x, hx, hm⟩ := P.exists_min_image (fun x => ‖x.2‖) hP
  have e : W = closedBall x.1 ‖x.2‖ \ ⋃ y ∈ N, ball y.1 ‖y.2‖ := by
    rw [hW] at ht0 ⊢
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_closedBall, Set.mem_iUnion, mem_ball, dist_eq_norm, not_exists, not_lt]
    refine and_congr_left fun _ => ⟨fun h => h x hx, fun h y hy => ?_⟩
    have h1 := ht0.1 x hx
    have h2 := ht0.1 y hy
    have h3 := hm y hy
    simp only [← dist_eq_norm] at h h1 h2 ⊢
    rw [dist_comm] at h1
    exact (dist_triangle_max t t0 _).trans (max_le ((dist_triangle_max t x.1 t0).trans (max_le (h.trans h3) (h1.trans h3))) h2)
  have hex : ∃ n, ∃ N : Finset (C × C), N.card = n ∧ W = closedBall x.1 ‖x.2‖ \ ⋃ y ∈ N, ball y.1 ‖y.2‖ := ⟨_, N, rfl, e⟩
  obtain ⟨L, hL, eL⟩ := Nat.find_spec hex
  have key : ∀ y ∈ L, ∃ t ∈ closedBall x.1 ‖x.2‖, t ∈ ball y.1 ‖y.2‖ ∧ ∀ z ∈ L, z ≠ y → t ∉ ball z.1 ‖z.2‖ := by
    intro y hy
    by_contra hc
    push Not at hc
    refine Nat.find_min hex (m := (L.erase y).card) (hL ▸ Finset.card_erase_lt_of_mem hy) ⟨_, rfl, ?_⟩
    rw [eL]
    ext t
    simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists, Finset.mem_erase]
    refine and_congr_right fun ht => ⟨fun h z hz => h z hz.2, fun h z hz hb => ?_⟩
    by_cases hzy : z = y
    · subst hzy
      obtain ⟨w, hw, hwz, hb'⟩ := hc t ht hb
      exact h w ⟨hwz, hw⟩ hb'
    · exact h z ⟨hzy, hz⟩ hb
  refine ⟨x, L, h0 x hx, eL, fun y hy => ?_⟩
  obtain ⟨t, ht, hty, ho⟩ := key y hy
  refine ⟨norm_pos_iff.1 (pos_of_mem_ball hty), fun s hs => ?_, fun z hz hzy => ?_⟩
  · rw [eL] at ht0
    have h1 : t0 ∉ ball y.1 ‖y.2‖ := fun h => ht0.2 (Set.mem_biUnion hy h)
    have h2 := ht0.1
    rw [mem_closedBall] at hs ht h2 ⊢
    rw [mem_ball] at hty h1
    have h3 : dist t0 t ≤ ‖x.2‖ := (dist_triangle_max t0 x.1 t).trans (max_le h2 (by rwa [dist_comm]))
    have h4 : ‖y.2‖ ≤ ‖x.2‖ := by
      rcases le_max_iff.1 (dist_triangle_max t0 t y.1) with h | h <;> linarith
    refine (dist_triangle_max s t _).trans (max_le ((dist_triangle_max s y.1 t).trans (max_le (hs.trans h4) ?_)) ht)
    rw [dist_comm]; linarith
  · obtain ⟨s, -, hsz, ho'⟩ := key z hz
    rcases IsUltrametricDist.ball_subset_trichotomy y.1 z.1 ‖y.2‖ ‖z.2‖ with h | h | h
    · exact absurd (h hty) (ho z hz hzy)
    · exact absurd (h hsz) (ho' y hy hzy.symm)
    · exact h

end ProPGrothendieck.SurfaceActionLimitTower.A

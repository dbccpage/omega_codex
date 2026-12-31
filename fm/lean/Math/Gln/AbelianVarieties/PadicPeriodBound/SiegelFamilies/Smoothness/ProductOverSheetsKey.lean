import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.ProperProjection

open Filter Topology Asymptotics
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.E
variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ B]

structure Gd (N : Set E) (T : E →L[ℂ] B) (d : B → ℂ) (c : ℝ) (δ : ℕ) : Prop where
  pol : d ∈ Pol B
  ne : ∃ η, d η ≠ 0
  c0 : 0 ≤ c
  bd : ∀ x ∈ N, ‖x‖ ≤ c * ‖T x‖
  cl : ∀ x ∈ closure N, d (T x) ≠ 0 → x ∈ N ∧ Sec N T x ∧ ∃ U ∈ 𝓝 x, Set.InjOn T (N ∩ U)
  fin : ∀ η, d η ≠ 0 → ∃ F : Finset E, (F : Set E) = {z ∈ N | T z = η} ∧ F.card ≤ δ

def IsNormOverSheets (N : Set E) (T : E →L[ℂ] B) (d : B → ℂ) (a : E →L[ℂ] ℂ) (G : B × ℂ → ℂ) : Prop :=
  G ∈ Pol (B × ℂ) ∧ ∀ η l (F : Finset E), d η ≠ 0 → (F : Set E) = {z ∈ N | T z = η} → G (η, l) = ∏ x ∈ F, (l - a x)

variable {N : Set E} {T : E →L[ℂ] B} {d : B → ℂ} {c : ℝ} {δ : ℕ} {a : E →L[ℂ] ℂ} {G : B × ℂ → ℂ}

theorem Gd.nm (h : Gd N T d c δ) (a : E →L[ℂ] ℂ) : ∃ G, IsNormOverSheets N T d a G := by
  have hd : (fun q : B × ℂ => d q.1) ∈ Pol (B × ℂ) := by
    simpa using pol_comp h.pol (ContinuousLinearMap.fst ℂ B ℂ) 0
  have hh := ext_pol hd (f := fun q => ∏ᶠ x ∈ {z ∈ N | T z = q.1}, (q.2 - a x)) (C := (1 + ‖a‖ * c) ^ δ) (k := δ)
    (fun q hq => ?_) (fun q hq => ?_)
  · obtain ⟨G, h1, h2⟩ := hh
    refine ⟨G, h1, fun η l F e hF => ?_⟩
    rw [h2 (η, l) e, ← hF, finprod_mem_coe_finset]
  · obtain ⟨F, hF, -⟩ := h.fin _ hq
    have m : ∀ x, x ∈ F ↔ x ∈ N ∧ T x = q.1 := fun x => Set.ext_iff.1 hF x
    obtain ⟨s, h1, h2⟩ := cover h.c0 h.bd (η₀ := q.1) F (fun x hx e => (m x).2 ⟨(h.cl x hx (e ▸ hq)).1, e⟩) fun x hx => by
      obtain ⟨u, v⟩ := (m x).1 hx
      exact ⟨v, (h.cl x (subset_closure u) (v ▸ hq)).2⟩
    have h3 : AnalyticAt ℂ (fun q : B × ℂ => ∏ x ∈ F, (q.2 - a (s x q.1))) q :=
      Finset.analyticAt_fun_prod F fun x hx =>
        analyticAt_snd.sub ((a.analyticAt _).comp (AnalyticAt.comp (f := Prod.fst) (h1 x hx) analyticAt_fst))
    refine h3.congr ?_
    filter_upwards [continuous_fst.continuousAt.eventually h2] with p hp
    change _ = ∏ᶠ x ∈ {z ∈ N | T z = p.1}, (p.2 - a x)
    rw [hp.1, finprod_mem_image hp.2, finprod_mem_coe_finset]
  · obtain ⟨F, hF, hδ⟩ := h.fin _ hq
    have m : ∀ x, x ∈ F ↔ x ∈ N ∧ T x = q.1 := fun x => Set.ext_iff.1 hF x
    have e0 : 0 ≤ ‖a‖ * c := mul_nonneg (norm_nonneg _) h.c0
    have e1 := norm_nonneg q
    have e2 := mul_nonneg e0 e1
    rw [← hF, finprod_mem_coe_finset, ← mul_pow, norm_prod]
    refine le_trans ?_ (pow_le_pow_right₀ (by nlinarith) hδ)
    rw [← Finset.prod_const]
    gcongr with x hx
    obtain ⟨u, v⟩ := (m x).1 hx
    have e3 := (a.le_opNorm x).trans (mul_le_mul_of_nonneg_left (h.bd x u) (norm_nonneg _))
    rw [v, ← mul_assoc] at e3
    have e4 := mul_le_mul_of_nonneg_left (norm_fst_le q) e0
    have e5 := norm_snd_le q
    have e6 := norm_sub_le q.2 (a x)
    nlinarith

theorem Gd.lim (h : Gd N T d c δ) (hG : IsNormOverSheets N T d a G) {η₀ : B} {l : ℂ} {κ : ℝ}
    (hκ : ∀ᶠ η in 𝓝 η₀, ∀ F : Finset E, (∀ x ∈ F, x ∈ N ∧ T x = η) → F.card ≤ δ → κ ≤ ‖∏ x ∈ F, (l - a x)‖) : κ ≤ ‖G (η₀, l)‖ := by
  obtain ⟨η, hη⟩ := h.ne
  have hc : Continuous fun η => ‖G (η, l)‖ := ((pol_cont hG.1).comp (Continuous.prodMk_left l)).norm
  refine ge_of_tendsto_of_frequently (hc.tendsto η₀) (((polynomialFunction_frequently_ne_zero h.pol hη η₀).and_eventually hκ).mono fun η e => ?_)
  obtain ⟨F, hF, hδ⟩ := h.fin _ e.1
  rw [hG.2 η l F e.1 hF]
  exact e.2 F (fun x hx => (Set.ext_iff.1 hF x).1 hx) hδ

theorem Gd.root (h : Gd N T d c δ) (hG : IsNormOverSheets N T d a G) {η₀ : B} {l : ℂ} (e : G (η₀, l) = 0) :
    ∃ x ∈ closure N, T x = η₀ ∧ a x = l := by
  by_contra hn
  have h1 := eventually_forall_fibre_of_proper (T := T.prod a) h.c0 (fun x hx => (h.bd x hx).trans (mul_le_mul_of_nonneg_left (norm_fst_le (T x, a x)) h.c0))
    (η₀ := (η₀, l)) (p := fun _ => False) fun x hx e => absurd ⟨x, hx, Prod.ext_iff.1 e⟩ hn
  rw [nhds_prod_eq] at h1
  obtain ⟨U, hU, U', hU', h2⟩ := mem_prod_iff.1 h1
  obtain ⟨ε, hε, h3⟩ := Metric.mem_nhds_iff.1 hU'
  have := h.lim hG (η₀ := η₀) (l := l) (κ := (min ε 1) ^ δ) ?_
  · rw [e, norm_zero] at this
    exact absurd this (not_le.2 (by positivity))
  filter_upwards [hU] with η hη F hF hδ
  refine prod_low F hδ (by positivity) (min_le_right _ _) fun x hx => (min_le_left _ _).trans ?_
  by_contra hlt
  refine h2 (Set.mk_mem_prod hη (h3 (a := a x) ?_)) x (hF x hx).1 (Prod.ext (hF x hx).2 rfl)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  exact not_le.1 hlt

theorem Gd.roots (h : Gd N T d c δ) (hG : IsNormOverSheets N T d a G) (η : B) : {l | G (η, l) = 0}.Finite := by
  have h1 : (fun l : ℂ => G (η, l)) ∈ Pol ℂ := by
    simpa using pol_comp hG.1 (ContinuousLinearMap.inr ℂ B ℂ) (η, 0)
  refine pol_fin h1 (t := ((‖a‖ * (c * ‖η‖) + 1 : ℝ) : ℂ)) fun e => ?_
  obtain ⟨x, hx, rfl, e⟩ := h.root hG e
  have h2 : ‖x‖ ≤ c * ‖T x‖ := closure_minimal (t := {x | ‖x‖ ≤ c * ‖T x‖}) h.bd (isClosed_le (by fun_prop) (by fun_prop)) hx
  have h3 := (a.le_opNorm x).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  rw [e, Complex.norm_real] at h3
  have := le_abs_self (‖a‖ * (c * ‖T x‖) + 1)
  rw [Real.norm_eq_abs] at h3
  linarith

theorem Gd.simple (h : Gd N T d c δ) (hG : IsNormOverSheets N T d a G) {x₀ : E} {U : Set E} (hU : U ∈ 𝓝 x₀) (hi : Set.InjOn T (N ∩ U))
    {A : Set E} (hA : A.Finite) (h1 : ∀ x ∈ closure N, T x = T x₀ → x = x₀ ∨ x ∈ A) (h2 : ∀ x ∈ A, a x ≠ a x₀) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ t in 𝓝[≠] (0 : ℂ), κ * ‖t‖ ≤ ‖G (T x₀, a x₀ + t)‖ := by
  have h3 : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ A, 2 * ε < ‖a x₀ - a x‖ := hA.eventually_all.2 fun x hx =>
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa [sub_eq_zero] using (h2 x hx).symm)
  obtain ⟨ε, ⟨h4, h5⟩, h6⟩ := (((h3.and (gt_mem_nhds zero_lt_one)).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and
    self_mem_nhdsWithin).exists
  have h6 : 0 < ε := h6
  refine ⟨ε ^ δ / 2, by positivity, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) h6), self_mem_nhdsWithin] with t ht t0
  rw [mem_ball_zero_iff] at ht
  have t1 : 0 < ‖t‖ := norm_pos_iff.2 t0
  have h7 := eventually_forall_fibre_of_proper h.c0 h.bd (η₀ := T x₀) (p := fun z => (z ∈ U ∧ ‖a x₀ - a z‖ < ‖t‖ / 2) ∨ 2 * ε < ‖a x₀ - a z‖) fun x hx e => by
    rcases h1 x hx e with rfl | hx
    · have : ∀ᶠ z in 𝓝 x, ‖a x - a z‖ < ‖t‖ / 2 :=
        ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using t0)
      filter_upwards [this, hU] with z u v
      exact Or.inl ⟨v, u⟩
    · have : ∀ᶠ z in 𝓝 x, 2 * ε < ‖a x₀ - a z‖ := ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (h4 x hx)
      exact this.mono fun z u => Or.inr u
  refine h.lim hG ?_
  filter_upwards [h7] with η hη F hF hδ
  refine le_trans (le_of_eq (by ring)) (prod_low' F hδ h6.le h5.le (ρ := ‖t‖ / 2) (by linarith) (U := U)
    (fun x hx y hy u v => hi ⟨(hF x hx).1, u⟩ ⟨(hF y hy).1, v⟩ ((hF x hx).2.trans (hF y hy).2.symm)) fun x hx => ?_)
  have e1 := norm_sub_le (a x₀ + t - a x) (a x₀ - a x)
  have e2 := norm_sub_le (a x₀ + t - a x) t
  rw [show a x₀ + t - a x - (a x₀ - a x) = t by ring] at e1
  rw [show a x₀ + t - a x - t = a x₀ - a x by ring] at e2
  rcases hη x (hF x hx).1 (hF x hx).2 with u | u
  · exact Or.inl ⟨u.1, by linarith [u.2]⟩
  · exact Or.inr (by linarith)

end MumfordTateTateForms.LG.LevelRing.E

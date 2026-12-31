import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.Statement
section
open Filter Topology
noncomputable section
namespace EisensteinContinuation
lemma fac (a : ℂ) (ha : a ≠ 0) (m : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
    (∀ s, g s ≠ 0) ∧ ∀ s, ‖s‖ ≤ ‖a‖ / 2 → ‖(s - a) ^ m * g s - 1‖ ≤ ε := by
  have h2 : Tendsto (fun N : ℕ => (m : ℝ) * (1 / 2) ^ N) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (m : ℝ)
    rwa [mul_zero] at this
  obtain ⟨N, hN⟩ := (h2.eventually (gt_mem_nhds (lt_min (half_pos hε) one_pos))).exists
  refine ⟨fun s => (-a)⁻¹ ^ m * Complex.exp (-(m * Complex.logTaylor (N + 1) (-s / a))), ?_, ?_, ?_⟩
  · unfold Complex.logTaylor
    fun_prop
  · intro s
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (neg_ne_zero.2 ha))) (Complex.exp_ne_zero _)
  · intro s hs
    have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
    set w := -s / a with hw
    have hw2 : ‖w‖ ≤ 1 / 2 := by
      rw [hw, norm_div, norm_neg, div_le_iff₀ ha']; linarith
    have hw1 : 1 + w ≠ 0 := by
      intro h
      have : w = -1 := by linear_combination h
      rw [this] at hw2; norm_num at hw2
    have e : (s - a) ^ m * ((-a)⁻¹ ^ m * Complex.exp (-(m * Complex.logTaylor (N + 1) w))) =
        Complex.exp (m * (Complex.log (1 + w) - Complex.logTaylor (N + 1) w)) := by
      rw [mul_sub, sub_eq_add_neg, sub_eq_add_neg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_log hw1,
        ← mul_assoc, ← mul_pow]
      congr 2
      rw [hw]; field_simp; ring
    have hb := Complex.norm_log_sub_logTaylor_le N (z := w) (by linarith)
    have hb2 : ‖w‖ ^ (N + 1) * (1 - ‖w‖)⁻¹ / (N + 1) ≤ (1 / 2) ^ N := by
      have i1 : ‖w‖ ^ (N + 1) ≤ (1 / 2) ^ (N + 1) := pow_le_pow_left₀ (norm_nonneg _) hw2 _
      have i2 : (1 - ‖w‖)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      have i3 : ‖w‖ ^ (N + 1) * (1 - ‖w‖)⁻¹ ≤ (1 / 2) ^ (N + 1) * 2 :=
        mul_le_mul i1 i2 (inv_nonneg.2 (by linarith)) (by positivity)
      have i4 : (1 / 2 : ℝ) ^ (N + 1) * 2 = (1 / 2) ^ N := by ring
      refine (div_le_self (mul_nonneg (by positivity) (inv_nonneg.2 (by linarith))) (by simp)).trans ?_
      linarith
    have hu : ‖(m : ℂ) * (Complex.log (1 + w) - Complex.logTaylor (N + 1) w)‖ ≤ m * (1 / 2) ^ N := by
      rw [norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hb.trans hb2) (Nat.cast_nonneg _)
    have l1 := lt_of_lt_of_le hN (min_le_left _ _)
    have l2 := lt_of_lt_of_le hN (min_le_right _ _)
    rw [e]
    refine (Complex.norm_exp_sub_one_le (hu.trans l2.le)).trans ?_
    linarith
lemma prod_diff {ι : Type} {f : ι → ℂ → ℂ} (hf : ∀ i, Differentiable ℂ (f i)) {u : ι → ℝ} (hu : Summable u)
    (h : ∀ R : ℝ, ∀ᶠ i in cofinite, ∀ s ∈ Metric.ball (0 : ℂ) R, ‖f i s‖ ≤ u i) :
    Differentiable ℂ fun s => ∏' i, (1 + f i s) := by
  intro s
  have := (Summable.hasProdLocallyUniformlyOn_one_add Metric.isOpen_ball hu (h (‖s‖ + 1))
    fun i => (hf i).continuous.continuousOn).differentiableOn
    (.of_forall fun _ ↦ by simpa [Finset.prod_fn] using
      DifferentiableOn.finsetProd (fun i _ ↦ ((hf i).const_add 1).differentiableOn)) Metric.isOpen_ball
  exact this.differentiableAt (Metric.isOpen_ball.mem_nhds (by simp))
theorem weierstrass (m : ℂ → ℕ) (hm : ∀ s₀, ∀ᶠ s in 𝓝[≠] s₀, m s = 0) : ∃ D : ℂ → ℂ, Differentiable ℂ D ∧
    D ≠ 0 ∧ ∀ s₀, ∃ D' : ℂ → ℂ, Differentiable ℂ D' ∧ ∀ s, D s = (s - s₀) ^ m s₀ * D' s := by
  classical
  set Z : Set ℂ := {s | m s ≠ 0}
  have hfin : ∀ R : ℝ, (Z ∩ Metric.closedBall 0 R).Finite := by
    intro R
    by_contra hinf
    obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf (isCompact_closedBall 0 R)
      Set.inter_subset_right
    rw [accPt_iff_frequently_nhdsNE] at hx
    obtain ⟨s, h1, h2⟩ := (hx.and_eventually (hm x)).exists
    exact h1.1 h2
  have hcnt : Z.Countable := by
    have : Z = ⋃ n : ℕ, Z ∩ Metric.closedBall 0 n := by
      ext s; simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_closedBall_zero_iff]
      exact ⟨fun h => (exists_nat_ge ‖s‖).imp fun n hn => ⟨h, hn⟩, fun ⟨_, h, _⟩ => h⟩
    rw [this]; exact Set.countable_iUnion fun n => (hfin n).countable
  have := hcnt.to_subtype
  obtain ⟨u, hu0, c, hc, -⟩ := NNReal.exists_pos_sum_of_countable (ε := 1) one_ne_zero Z
  have hu : Summable fun i => (u i : ℝ) := NNReal.summable_coe.2 hc.summable
  have hg : ∀ a : Z, ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ (∀ s, g s ≠ 0) ∧ (a.1 ≠ 0 →
      ∀ s, ‖s‖ ≤ ‖a.1‖ / 2 → ‖(s - a) ^ m a * g s - 1‖ ≤ u a) := by
    intro a
    by_cases ha : a.1 = 0
    · exact ⟨1, differentiable_const _, fun _ => one_ne_zero, fun h => (h ha).elim⟩
    · obtain ⟨g, h1, h2, h3⟩ := fac a ha (m a) (u a) (hu0 a)
      exact ⟨g, h1, h2, fun _ => h3⟩
  choose g g1 g2 g3 using hg
  set f : Z → ℂ → ℂ := fun a s => (s - a) ^ m a * g a s - 1 with hf
  have fd : ∀ a, Differentiable ℂ (f a) := fun a => by have := g1 a; simp only [hf]; fun_prop
  have fb : ∀ R : ℝ, ∀ᶠ i in cofinite, ∀ s ∈ Metric.ball (0 : ℂ) R, ‖f i s‖ ≤ u i := by
    intro R
    have : ((↑) ⁻¹' (Z ∩ Metric.closedBall 0 (2 * |R|)) : Set Z).Finite :=
      (hfin _).preimage Subtype.val_injective.injOn
    filter_upwards [this.compl_mem_cofinite] with a ha s hs
    have h1 : 2 * |R| < ‖a.1‖ := by
      by_contra h; exact ha ⟨a.2, by simpa using h⟩
    have h2 : ‖s‖ < R := by simpa using hs
    have := le_abs_self R
    exact g3 a (by rintro h; rw [h, norm_zero] at h1; linarith [abs_nonneg R]) s (by linarith)
  have fs : ∀ s, Summable fun a => ‖f a s‖ := fun s =>
    hu.of_norm_bounded_eventually ((fb (‖s‖ + 1)).mono fun a ha => by simpa using ha s (by simp))
  refine ⟨fun s => ∏' a, (1 + f a s), prod_diff fd hu fb, ?_, fun s₀ => ?_⟩
  · obtain ⟨s, hs⟩ : ∃ s, s ∉ Z := by
      by_contra h; push Not at h
      exact not_countable_complex (hcnt.mono fun s _ => h s)
    intro h0
    refine tprod_one_add_ne_zero_of_summable (f := fun a => f a s) (fun a => ?_) (fs s) (congrFun h0 s)
    simp only [hf, add_sub_cancel]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 fun h => hs (h ▸ a.2))) (g2 a s)
  · by_cases h : s₀ ∈ Z
    · refine ⟨fun s => g ⟨s₀, h⟩ s * ∏' a, (1 + (if a = ⟨s₀, h⟩ then 0 else f a) s), (g1 _).mul
        (prod_diff (fun a => by split_ifs; exacts [differentiable_const _, fd a]) hu fun R =>
          (fb R).mono fun a ha s hs => by split_ifs; exacts [by simp, ha s hs]), fun s => ?_⟩
      have e1 : (∏' a, (1 + f a s)) = (1 + f ⟨s₀, h⟩ s) * ∏' a, if a = ⟨s₀, h⟩ then 1 else (1 + f a s) := by
        refine Multipliable.tprod_eq_mul_tprod_ite' (f := fun a => 1 + f a s) ⟨s₀, h⟩ ?_
        have : Function.update (fun a => 1 + f a s) ⟨s₀, h⟩ 1 =
            fun a => 1 + (if a = ⟨s₀, h⟩ then 0 else f a s) := by
          funext a; rw [Function.update_apply]; split_ifs <;> simp
        rw [this]
        exact multipliable_one_add_of_summable ((fs s).of_nonneg_of_le (fun _ => norm_nonneg _)
          fun a => by split_ifs <;> simp)
      have e2 : (1 + f ⟨s₀, h⟩ s) = (s - s₀) ^ m s₀ * g ⟨s₀, h⟩ s := by simp only [hf, add_sub_cancel]
      have e3 : (∏' a, if a = ⟨s₀, h⟩ then 1 else (1 + f a s)) =
          ∏' a, (1 + (if a = ⟨s₀, h⟩ then 0 else f a) s) := tprod_congr fun a => by split_ifs <;> simp
      show (∏' a, (1 + f a s)) = _
      rw [e1, e2, e3, mul_assoc]
    · have : m s₀ = 0 := by simpa [Z] using h
      exact ⟨_, prod_diff fd hu fb, fun s => by simp [this]⟩
end EisensteinContinuation
end
end
section
open Filter Topology
noncomputable section
namespace EisensteinContinuation
variable {X : Type} {𝒞 : Submodule ℂ (X → ℂ)} {nrm : X → ℝ}
lemma Good.near {s₀ : ℂ} {G : ℂ → X → ℂ} (h : Good 𝒞 nrm s₀ G) : ∀ᶠ s in 𝓝 s₀, Good 𝒞 nrm s G := by
  obtain ⟨δ, hδ, h1, h2, B, r, h3⟩ := h
  filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball s hs
  exact ⟨ε, hε, fun x => (h1 x).mono hb, fun t ht => h2 t (hb ht), B, r, fun t ht => h3 t (hb ht)⟩
lemma Good.smul (hn : ∀ x, 1 ≤ nrm x) {s₀ : ℂ} {G G' : ℂ → X → ℂ} (h : Good 𝒞 nrm s₀ G) {a : ℂ → ℂ}
    (ha : AnalyticAt ℂ a s₀) (e : ∀ᶠ s in 𝓝 s₀, G' s = a s • G s) : Good 𝒞 nrm s₀ G' := by
  obtain ⟨δ, hδ, h1, h2, B, r, h3⟩ := h
  have hb : ∀ᶠ s in 𝓝 s₀, ‖a s‖ < ‖a s₀‖ + 1 := ha.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff_ball.1
    ((e.and (ha.eventually_analyticAt.and hb)).and (Metric.ball_mem_nhds s₀ hδ))
  refine ⟨ε, hε, fun x => ?_, fun s hs => ?_, (‖a s₀‖ + 1) * B, r, fun s hs x => ?_⟩
  · refine DifferentiableOn.congr (f := fun s => a s * G s x)
      (DifferentiableOn.mul (fun s hs => (hh s hs).1.2.1.differentiableAt.differentiableWithinAt)
        ((h1 x).mono fun s hs => (hh s hs).2)) fun s hs => by rw [(hh s hs).1.1]; rfl
  · rw [(hh s hs).1.1]; exact 𝒞.smul_mem _ (h2 s (hh s hs).2)
  · rw [(hh s hs).1.1, Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul (hh s hs).1.2.2.le (h3 s (hh s hs).2 x) (norm_nonneg _) (by positivity)
lemma Good.an {s₀ : ℂ} {G : ℂ → X → ℂ} (h : Good 𝒞 nrm s₀ G) :
    ∀ᶠ s in 𝓝 s₀, ∀ x, AnalyticAt ℂ (fun s => G s x) s := by
  obtain ⟨δ, hδ, h1, -⟩ := h
  filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs x
  exact (h1 x).analyticAt (Metric.isOpen_ball.mem_nhds hs)
lemma ev_of_fr {s₀ : ℂ} {G G' e e' : ℂ → X → ℂ} {m m' : ℕ} (h : Good 𝒞 nrm s₀ G) (h' : Good 𝒞 nrm s₀ G')
    (he : ∀ᶠ s in 𝓝[≠] s₀, G s = (s - s₀) ^ m • e s) (he' : ∀ᶠ s in 𝓝[≠] s₀, G' s = (s - s₀) ^ m' • e' s)
    (fr : ∃ᶠ s in 𝓝[≠] s₀, e s = e' s) : ∀ᶠ s in 𝓝[≠] s₀, e s = e' s := by
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h.an.and h'.an)
  have key : ∀ x, Set.EqOn (fun s => (s - s₀) ^ m' * G s x - (s - s₀) ^ m * G' s x) 0 (Metric.ball s₀ δ) := by
    intro x
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero (fun s hs => ?_)
      (convex_ball s₀ δ).isPreconnected (Metric.mem_ball_self hδ) ((fr.and_eventually (he.and he')).mono
        fun s hs => by simp only [hs.2.1, hs.2.2, hs.1, Pi.smul_apply, smul_eq_mul]; ring)
    exact (((analyticAt_id.sub analyticAt_const).pow _).mul ((hb s hs).1 x)).sub
      (((analyticAt_id.sub analyticAt_const).pow _).mul ((hb s hs).2 x))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s₀ hδ), he, he']
    with s hs hs' a b
  funext x
  have h1 := key x hs'
  have h2 : (s - s₀) ^ m * (s - s₀) ^ m' ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hs)) (pow_ne_zero _ (sub_ne_zero.2 hs))
  simp only [a, b, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
  exact mul_left_cancel₀ h2 (by linear_combination h1)
lemma strip_conv (R : ℝ) : Convex ℝ {s : ℂ | |s.re| < R} := by
  have : {s : ℂ | |s.re| < R} = {s : ℂ | -R < s.re} ∩ {s : ℂ | s.re < R} := by ext s; simp [abs_lt]
  rw [this]; exact (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)
theorem glue : StripGluing := by
  classical
  intro X 𝒞 nrm R₀ V e₀ e hn hV ⟨v, hv⟩ hVR h
  have cmp : ∀ R > R₀, ∀ R' > R₀, ∀ s₀ : ℂ, |s₀.re| < R → |s₀.re| < R' → ∀ᶠ s in 𝓝[≠] s₀, e R s = e R' s := by
    intro R hR R' hR'
    have : {s : ℂ | |s.re| < min R R'} ⊆ {x | ∀ᶠ s in 𝓝[≠] x, e R s = e R' s} := by
      refine (strip_conv _).isPreconnected.subset_left_of_subset_union
        (v := {x | ∀ᶠ s in 𝓝[≠] x, ¬ e R s = e R' s})
        isOpen_setOfPred_eventually_nhdsWithin isOpen_setOfPred_eventually_nhdsWithin ?_ ?_
        ⟨v, lt_min ((hVR v hv).trans hR) ((hVR v hv).trans hR'), ?_⟩
      · rw [Set.disjoint_left]
        intro x h1 h2
        obtain ⟨s, a, b⟩ := (Eventually.and (f := 𝓝[≠] x) (p := fun s => e R s = e R' s)
          (q := fun s => ¬ e R s = e R' s) h1 h2).exists
        exact b a
      · intro x hx
        by_cases fr : ∃ᶠ s in 𝓝[≠] x, e R s = e R' s
        · obtain ⟨m, G, g1, g2⟩ := (h R hR).2 x (lt_of_lt_of_le hx (min_le_left _ _))
          obtain ⟨m', G', g1', g2'⟩ := (h R' hR').2 x (lt_of_lt_of_le hx (min_le_right _ _))
          exact Or.inl (ev_of_fr g1 g1' g2 g2' fr)
        · exact Or.inr (not_frequently.1 fr)
      · exact mem_nhdsWithin_of_mem_nhds (mem_of_superset (hV.mem_nhds hv) fun s hs =>
          ((h R hR).1 s hs).trans ((h R' hR').1 s hs).symm)
    exact fun s₀ a b => this (lt_min a b)
  set ρ : ℕ → ℝ := fun n => |R₀| + 1 + n with hρ
  have hρ0 : ∀ n, ρ n > R₀ := fun n => by
    have := le_abs_self R₀; have : (0 : ℝ) ≤ n := n.cast_nonneg; simp only [hρ]; linarith
  set E : ℂ → X → ℂ := fun s => e (ρ ⌈|s.re|⌉₊) s with hE
  have loc : ∀ s₀ : ℂ, ∃ m : ℕ, ∃ G, Good 𝒞 nrm s₀ G ∧ ∀ᶠ s in 𝓝 s₀, G s = (s - s₀) ^ m • E s := by
    intro s₀
    set n₀ := ⌈|s₀.re|⌉₊
    have h0 : |s₀.re| < ρ n₀ := by
      have := Nat.le_ceil |s₀.re|; have := abs_nonneg R₀; simp only [hρ]; linarith
    obtain ⟨m, G, g1, g2⟩ := (h _ (hρ0 n₀)).2 s₀ h0
    have a : ∀ᶠ s in 𝓝[≠] s₀, ∀ n ∈ Finset.range (n₀ + 2), |s₀.re| < ρ n → e (ρ n) s = e (ρ n₀) s := by
      rw [eventually_all_finset]
      intro n _
      by_cases hh : |s₀.re| < ρ n
      · exact (cmp _ (hρ0 n) _ (hρ0 n₀) s₀ hh h0).mono fun s hs _ => hs
      · exact .of_forall fun s h' => (hh h').elim
    have b : ∀ᶠ s in 𝓝[≠] s₀, G s = (s - s₀) ^ m • E s := by
      filter_upwards [a, g2, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s₀ one_pos)] with s hs h2 h3
      have d1 : |s.re - s₀.re| < 1 := by
        rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans_lt (by simpa [dist_eq_norm] using h3)
      have d2 := abs_abs_sub_abs_le_abs_sub s.re s₀.re
      have d3 := abs_lt.1 (d2.trans_lt d1)
      rw [h2, hE]
      congr 1
      refine (hs _ ?_ ?_).symm
      · rw [Finset.mem_range, Nat.lt_succ_iff, Nat.ceil_le]
        have := Nat.le_ceil |s₀.re|
        push_cast; linarith
      · have := Nat.le_ceil |s.re|; have := abs_nonneg R₀; simp only [hρ]; linarith
    refine ⟨m + 1, fun s => (s - s₀) • G s, g1.smul hn (a := fun s => s - s₀)
      (analyticAt_id.sub analyticAt_const) (.of_forall fun _ => rfl), ?_⟩
    rw [eventually_nhdsWithin_iff] at b
    filter_upwards [b] with s hs
    by_cases e1 : s = s₀
    · simp [e1]
    · rw [hs e1, smul_smul, pow_succ']
  obtain ⟨D, hD, hD0, hD'⟩ := weierstrass (fun s => Nat.find (loc s)) fun s₀ => by
    obtain ⟨m, G, g1, g2⟩ := loc s₀
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (g1.near.and g2.eventually_nhds)]
      with s hs ⟨h1, h2⟩
    rw [Nat.find_eq_zero]
    have hs' : s - s₀ ≠ 0 := sub_ne_zero.2 hs
    refine ⟨E, h1.smul hn (a := fun t => ((t - s₀) ^ m)⁻¹)
      (((analyticAt_id.sub analyticAt_const).pow _).inv (pow_ne_zero _ hs')) ?_, by simp⟩
    filter_upwards [h2, isOpen_ne.mem_nhds hs] with t ht ht'
    rw [ht, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (sub_ne_zero.2 ht')), one_smul]
  refine ⟨D, fun s => D s • E s, hD, hD0, fun s₀ => ?_, fun s hs => by
    simp only [hE, (h _ (hρ0 _)).1 s hs]⟩
  obtain ⟨G, g1, g2⟩ := Nat.find_spec (loc s₀)
  obtain ⟨D', d1, d2⟩ := hD' s₀
  refine g1.smul hn (d1.analyticAt s₀) (g2.mono fun s hs => ?_)
  rw [hs, d2, smul_smul, mul_comm]
end EisensteinContinuation
end
end

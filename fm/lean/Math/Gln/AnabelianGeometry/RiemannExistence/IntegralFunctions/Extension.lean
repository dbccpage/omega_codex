import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctionRing
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Regularity.RestrictionToLines

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical Topology
open MvPolynomial Filter

theorem isPreconnected_ball_diff_finite (c : ℂ) {r : ℝ} (hr : 0 < r) (F : Set ℂ) (hF : F.Finite) :
    IsPreconnected (Metric.ball c r \ F) := by
  set e := OpenPartialHomeomorph.univBall c r
  have hsrc : ∀ w, w ∈ e.source := fun w => by
    rw [OpenPartialHomeomorph.univBall_source]; trivial
  have htgt : e.target = Metric.ball c r := OpenPartialHomeomorph.univBall_target c hr
  have himg : Metric.ball c r \ F = e '' (e ⁻¹' F)ᶜ := by
    ext z; constructor
    · rintro ⟨hz, hzF⟩
      have hzt : z ∈ e.target := by rw [htgt]; exact hz
      refine ⟨e.symm z, ?_, e.right_inv hzt⟩
      simp only [Set.mem_compl_iff, Set.mem_preimage]
      rw [e.right_inv hzt]; exact hzF
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, hw⟩
      have := e.map_source (hsrc w)
      rwa [htgt] at this
  rw [himg]
  have hinj : Set.InjOn e (e ⁻¹' F) := fun a _ b _ hab => e.injOn (hsrc a) (hsrc b) hab
  have hc : (e ⁻¹' F).Countable := hF.countable.preimage_of_injOn hinj
  have hpc : IsPreconnected (e ⁻¹' F)ᶜ :=
    (hc.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  exact hpc.image _ (e.continuousOn.mono fun w _ => hsrc w)

theorem finite_zeros_on_line {n : ℕ} (q : MvPolynomial (Fin n) ℂ) (a v : Fin n → ℂ) (hq : eval a q ≠ 0) :
    {z : ℂ | eval (a + z • v) q = 0}.Finite := by
  set φ : Fin n → Polynomial ℂ := fun k => Polynomial.C (a k) + Polynomial.X * Polynomial.C (v k)
  have hρ : ∀ z : ℂ, (MvPolynomial.aeval φ q).eval z = eval (a + z • v) q := by
    intro z
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have hfun : (fun k => Polynomial.aeval z (φ k)) = a + z • v := by
      funext k; simp [φ]; ring
    rw [hfun]; rfl
  have hne : MvPolynomial.aeval φ q ≠ 0 := by
    intro h0; apply hq
    have := hρ 0
    rw [h0, Polynomial.eval_zero] at this
    simpa using this.symm
  refine (MvPolynomial.aeval φ q).roots.toFinset.finite_toSet.subset fun z hz => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, hρ]; exact hz

theorem dense_setOf_eval_ne_zero {n : ℕ} (q : MvPolynomial (Fin n) ℂ) (hq : q ≠ 0) :
    Dense {x : Fin n → ℂ | eval x q ≠ 0} := by
  obtain ⟨a0, ha0⟩ : ∃ a0, eval a0 q ≠ 0 := by
    by_contra hc; push Not at hc
    exact hq (MvPolynomial.funext fun x => by simpa using hc x)
  intro x
  have hL : Continuous fun z : ℂ => a0 + z • (x - a0) := continuous_const.add (continuous_id.smul continuous_const)
  have hF := finite_zeros_on_line q a0 (x - a0) ha0
  have h1 : (1 : ℂ) ∈ closure (Set.univ \ {z : ℂ | eval (a0 + z • (x - a0)) q = 0}) :=
    (dense_univ.sdiff_finite hF) 1
  have h2 := image_closure_subset_closure_image hL ⟨1, h1, rfl⟩
  rw [show (fun z : ℂ => a0 + z • (x - a0)) 1 = x by simp] at h2
  refine closure_mono ?_ h2
  rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
  exact hz

theorem exists_isPreconnected_subset_ball_nonvanishing {n : ℕ} (q : MvPolynomial (Fin n) ℂ) (x0 a c : Fin n → ℂ) (ρ : ℝ)
    (ha : dist a x0 < ρ) (hc : dist c x0 < ρ) (hqa : eval a q ≠ 0) (hqc : eval c q ≠ 0) :
    ∃ t ⊆ Metric.ball x0 (3 * ρ) ∩ {x | eval x q ≠ 0}, a ∈ t ∧ c ∈ t ∧ IsPreconnected t := by
  have hL : Continuous fun z : ℂ => a + z • (c - a) := continuous_const.add (continuous_id.smul continuous_const)
  have hF := finite_zeros_on_line q a (c - a) hqa
  rw [dist_eq_norm] at ha hc
  refine ⟨(fun z : ℂ => a + z • (c - a)) '' (Metric.ball (1/2 : ℂ) 1 \ {z : ℂ | eval (a + z • (c - a)) q = 0}),
    ?_, ⟨0, ⟨?_, ?_⟩, by simp⟩, ⟨1, ⟨?_, ?_⟩, by simp⟩,
    (isPreconnected_ball_diff_finite _ one_pos _ hF).image _ hL.continuousOn⟩
  · rintro _ ⟨z, ⟨hz, hzF⟩, rfl⟩
    refine ⟨?_, hzF⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have hid : a + z • (c - a) - x0 = (1/2 : ℂ) • ((a - x0) + (c - x0)) + (z - 1/2) • (c - a) := by
      module
    rw [hid]
    have h1 : ‖(1/2 : ℂ) • ((a - x0) + (c - x0))‖ < ρ := by
      rw [norm_smul, show ‖(1/2 : ℂ)‖ = 1/2 by norm_num]
      have := norm_add_le (a - x0) (c - x0)
      linarith
    have h2 : ‖(z - 1/2) • (c - a)‖ ≤ ‖c - a‖ := by
      rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hz.le
    have h3 : ‖c - a‖ ≤ ‖c - x0‖ + ‖a - x0‖ := by
      have : c - a = (c - x0) - (a - x0) := by abel
      rw [this]; exact norm_sub_le _ _
    calc _ ≤ _ := norm_add_le _ _
      _ < 3 * ρ := by linarith
  · rw [Metric.mem_ball, dist_eq_norm]; norm_num
  · simpa using hqa
  · rw [Metric.mem_ball, dist_eq_norm]; norm_num
  · simpa using hqc

theorem exists_isPreconnected_local_nonvanishing {n : ℕ} (h : MvPolynomial (Fin n) ℂ) {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h)
    (hp : IsLocalHomeomorph p) (q : MvPolynomial (Fin n) ℂ) (y0 : Y) (U0 : Set Y) (hU0 : U0 ∈ 𝓝 y0) :
    ∃ W ∈ 𝓝 y0, W ⊆ U0 ∧ ∀ y1 ∈ W, ∀ y2 ∈ W, eval (p y1 : Fin n → ℂ) q ≠ 0 → eval (p y2 : Fin n → ℂ) q ≠ 0 →
      ∃ t ⊆ U0 ∩ {y | eval (p y : Fin n → ℂ) q ≠ 0}, y1 ∈ t ∧ y2 ∈ t ∧ IsPreconnected t := by
  obtain ⟨e, hy0, hpe⟩ := hp y0
  have hUo : IsOpen (NonvanishingLocus₃ h) := isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
  have hOo : IsOpen (interior U0 ∩ e.source) := isOpen_interior.inter e.open_source
  have hy0O : y0 ∈ interior U0 ∩ e.source := ⟨mem_interior_iff_mem_nhds.2 hU0, hy0⟩
  have hGo : IsOpen (Subtype.val '' (p '' (interior U0 ∩ e.source))) :=
    hUo.isOpenMap_subtype_val _ (hp.isOpenMap _ hOo)
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.1 hGo _ ⟨p y0, ⟨y0, hy0O, rfl⟩, rfl⟩
  have hWo : IsOpen (interior U0 ∩ e.source ∩ p ⁻¹' (Subtype.val ⁻¹' Metric.ball (p y0 : Fin n → ℂ) (ρ' / 3))) :=
    hOo.inter ((Metric.isOpen_ball.preimage continuous_subtype_val).preimage hp.continuous)
  refine ⟨_, hWo.mem_nhds ⟨hy0O, show (p y0 : Fin n → ℂ) ∈ Metric.ball (p y0 : Fin n → ℂ) (ρ' / 3) from
    Metric.mem_ball_self (by positivity)⟩, fun y hy => interior_subset hy.1.1,
    fun y1 hy1 y2 hy2 hq1 hq2 => ?_⟩
  obtain ⟨t0, ht0, ha, hc, ht0c⟩ := exists_isPreconnected_subset_ball_nonvanishing q (p y0) (p y1) (p y2) (ρ' / 3) hy1.2 hy2.2 hq1 hq2
  have h3 : 3 * (ρ' / 3) = ρ' := by ring
  rw [h3] at ht0
  have ht0G : t0 ⊆ Subtype.val '' (p '' (interior U0 ∩ e.source)) := fun x hx => hball (ht0 hx).1
  have himg : Subtype.val '' (Subtype.val ⁻¹' t0 : Set (NonvanishingLocus₃ h)) = t0 :=
    Set.image_preimage_eq_of_subset fun x hx => by
      obtain ⟨u, -, hu⟩ := ht0G hx; exact ⟨u, hu⟩
  have ht0'c : IsPreconnected (Subtype.val ⁻¹' t0 : Set (NonvanishingLocus₃ h)) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]; exact ht0c
  have ht0'O : ∀ x ∈ (Subtype.val ⁻¹' t0 : Set (NonvanishingLocus₃ h)), ∃ o ∈ interior U0 ∩ e.source, p o = x := by
    intro x hx
    obtain ⟨u, ⟨o, ho, rfl⟩, hu⟩ := ht0G hx
    exact ⟨o, ho, Subtype.ext hu⟩
  have htarget : (Subtype.val ⁻¹' t0 : Set (NonvanishingLocus₃ h)) ⊆ e.target := by
    intro x hx; obtain ⟨o, ho, rfl⟩ := ht0'O x hx; rw [hpe]; exact e.map_source ho.2
  refine ⟨e.symm '' (Subtype.val ⁻¹' t0), ?_, ⟨p y1, ha, ?_⟩, ⟨p y2, hc, ?_⟩,
    ht0'c.image _ (e.continuousOn_symm.mono htarget)⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨o, ho, rfl⟩ := ht0'O x hx
    have : e.symm (p o) = o := by rw [hpe]; exact e.left_inv ho.2
    rw [this]
    exact ⟨interior_subset ho.1, (ht0 hx).2⟩
  · rw [hpe]; exact e.left_inv hy1.1.2
  · rw [hpe]; exact e.left_inv hy2.1.2

theorem pow_card_le_norm_prod_sub₄ (x : ℂ) (ε : ℝ) (hε : 0 ≤ ε) : ∀ s : Multiset ℂ, (∀ r ∈ s, ε ≤ ‖x - r‖) →
    ε ^ Multiset.card s ≤ ‖(s.map fun r => x - r).prod‖ := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; simp
  | cons a s ih =>
    intro hs
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, pow_succ']
    exact mul_le_mul (hs a (Multiset.mem_cons.2 (Or.inl rfl)))
      (ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)) (pow_nonneg hε _) (norm_nonneg _)

theorem exists_finset_roots_near (d : ℕ) (c0 : Fin d → ℂ) : ∃ R : Finset ℂ, ∀ ε > 0, ∃ δ > 0, ∀ c : Fin d → ℂ,
    (∀ i, ‖c i - c0 i‖ < δ) → ∀ x : ℂ, x ^ d + ∑ i, c i * x ^ (i : ℕ) = 0 → ∃ r ∈ R, ‖x - r‖ < ε := by
  set P0 : Polynomial ℂ := Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c0 i) * Polynomial.X ^ (i : ℕ)
  have hmon : P0.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt c0)
  have hdeg : P0.natDegree = d := by
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt
      (by rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt c0), Polynomial.natDegree_X_pow]
  have hev : ∀ x, P0.eval x = x ^ d + ∑ i, c0 i * x ^ (i : ℕ) := by
    intro x; simp [P0, Polynomial.eval_finsetSum]
  have hprod : ∀ x, P0.eval x = (P0.roots.map fun r => x - r).prod := by
    intro x
    conv_lhs => rw [← Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
      IsAlgClosed.card_roots_eq_natDegree]
    rw [Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro r _; simp
  have hcard : Multiset.card P0.roots = d := by rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
  refine ⟨P0.roots.toFinset, fun ε hε => ?_⟩
  set K : ℝ := 1 + d + ∑ i, ‖c0 i‖ with hK
  have hK0 : 0 ≤ K := by positivity
  set Cst : ℝ := d * (1 + K) ^ d + 1 with hCst'
  have hCst : 0 < Cst := by positivity
  refine ⟨min 1 (ε ^ d / Cst), by positivity, fun c hc x hx => ?_⟩
  by_contra hno
  push Not at hno
  have hge : ε ^ d ≤ ‖P0.eval x‖ := by
    rw [hprod, ← hcard]
    exact pow_card_le_norm_prod_sub₄ x ε hε.le _ fun r hr => hno r (Multiset.mem_toFinset.2 hr)
  have hcb : ∀ i, ‖c i‖ ≤ ‖c0 i‖ + 1 := fun i => by
    have h1 := norm_sub_norm_le (c i) (c0 i)
    have h2 := hc i
    have h3 := min_le_left (1 : ℝ) (ε ^ d / Cst)
    linarith
  have hx1 : ‖x‖ ≤ K := by
    have h1 := norm_root_le_one_add_sum_norm d c x hx
    have h2 : ∑ i, ‖c i‖ ≤ ∑ i, (‖c0 i‖ + 1) := Finset.sum_le_sum fun i _ => hcb i
    rw [Finset.sum_add_distrib] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h2
    rw [hK]; linarith
  have hdiff : P0.eval x = ∑ i, (c0 i - c i) * x ^ (i : ℕ) := by
    rw [hev]; simp only [sub_mul, Finset.sum_sub_distrib]; linear_combination hx
  have hle : ‖P0.eval x‖ ≤ d * min 1 (ε ^ d / Cst) * (1 + K) ^ d := by
    rw [hdiff]
    calc _ ≤ ∑ i : Fin d, ‖(c0 i - c i) * x ^ (i : ℕ)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin d, min 1 (ε ^ d / Cst) * (1 + K) ^ d := Finset.sum_le_sum fun i _ => by
          rw [norm_mul, norm_pow]
          refine mul_le_mul (by rw [norm_sub_rev]; exact (hc i).le) ?_ (by positivity) (by positivity)
          calc ‖x‖ ^ (i : ℕ) ≤ (1 + K) ^ (i : ℕ) := pow_le_pow_left₀ (norm_nonneg _) (by linarith) _
            _ ≤ (1 + K) ^ d := pow_le_pow_right₀ (by linarith) i.2.le
      _ = _ := by simp [Finset.sum_const, Finset.card_univ]; ring
  have hlt : d * min 1 (ε ^ d / Cst) * (1 + K) ^ d < ε ^ d := by
    have hm : min 1 (ε ^ d / Cst) ≤ ε ^ d / Cst := min_le_right _ _
    have hεd : 0 < ε ^ d := by positivity
    calc d * min 1 (ε ^ d / Cst) * (1 + K) ^ d ≤ d * (ε ^ d / Cst) * (1 + K) ^ d := by gcongr
      _ = ε ^ d * (d * (1 + K) ^ d / Cst) := by ring
      _ < ε ^ d * 1 := by
          gcongr
          rw [div_lt_one hCst, hCst']; linarith
      _ = ε ^ d := mul_one _
  linarith

theorem extend {n : ℕ} (h : MvPolynomial (Fin n) ℂ) {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h)
    (hp : IsCoveringMap p) (hfin : ∀ x, (p ⁻¹' {x}).Finite) (q : MvPolynomial (Fin n) ℂ) (hq : q ≠ 0)
    (b : Y → ℂ) (hb : ContinuousOn b {y | eval (p y : Fin n → ℂ) q ≠ 0})
    (hi : IntegralOverLocalizationAway h (fun y : {y : Y // eval (p y : Fin n → ℂ) q ≠ 0} => (p y.1 : Fin n → ℂ)) (fun y => b y.1)) :
    ∃ b' ∈ IntegralContinuousFunctions h p, ∀ y, eval (p y : Fin n → ℂ) q ≠ 0 → b' y = b y := by
  set S : Set Y := {y | eval (p y : Fin n → ℂ) q ≠ 0} with hS
  obtain ⟨d, N, a, hroot⟩ := hi
  have hpc : Continuous p := hp.continuous
  have hev : ∀ F : MvPolynomial (Fin n) ℂ, Continuous fun y => eval (p y : Fin n → ℂ) F := fun F =>
    (MvPolynomial.continuous_eval F).comp (continuous_subtype_val.comp hpc)
  set α : Fin d → Y → ℂ := fun i y => eval (p y : Fin n → ℂ) (a i) / eval (p y : Fin n → ℂ) h ^ N with hαdef
  have hα : ∀ i, Continuous (α i) := fun i =>
    (hev (a i)).div ((hev h).pow N) (fun y => pow_ne_zero _ (p y).2)
  have heq : ∀ y ∈ S, b y ^ d + ∑ i, α i y * b y ^ (i : ℕ) = 0 := fun y hy => hroot ⟨y, hy⟩
  have hSd : Dense S := by
    have hUo : IsOpen (NonvanishingLocus₃ h) := isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
    have hZ' : Dense {x : NonvanishingLocus₃ h | eval (x : Fin n → ℂ) q ≠ 0} :=
      (dense_setOf_eval_ne_zero q hq).preimage hUo.isOpenMap_subtype_val
    exact hZ'.preimage hp.isLocalHomeomorph.isOpenMap
  have hlim : ∀ y0, ∃ L, Tendsto b (𝓝[S] y0) (𝓝 L) := by
    intro y0
    obtain ⟨R, hR⟩ := exists_finset_roots_near d (fun i => α i y0)
    have hnear : ∀ ε > 0, ∃ U ∈ 𝓝 y0, ∀ y ∈ U ∩ S, ∃ r ∈ R, ‖b y - r‖ < ε := by
      intro ε hε
      obtain ⟨δ, hδ, hδR⟩ := hR ε hε
      refine ⟨{y | ∀ i, ‖α i y - α i y0‖ < δ}, ?_, fun y hy => hδR _ hy.1 _ (heq y hy.2)⟩
      refine Filter.eventually_all.2 fun i => ?_
      exact (Metric.tendsto_nhds.1 (hα i).continuousAt.tendsto δ hδ).mono fun y hy => by
        rwa [dist_eq_norm] at hy
    obtain ⟨ε0, hε0, hsep⟩ : ∃ ε0 > 0, ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → 2 * ε0 ≤ ‖r - r'‖ := by
      have hevs : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ pr ∈ R ×ˢ R, pr.1 ≠ pr.2 → 2 * ε ≤ ‖pr.1 - pr.2‖ := by
        rw [Filter.eventually_all_finset]
        intro pr _
        by_cases hpr : pr.1 = pr.2
        · exact Filter.Eventually.of_forall fun _ hne => absurd hpr hne
        · have hpos : 0 < ‖pr.1 - pr.2‖ / 2 := by
            have := norm_pos_iff.2 (sub_ne_zero.2 hpr); positivity
          filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hpos)] with ε hε _
          linarith
      obtain ⟨ε, hε, hεpos⟩ := (hevs.and self_mem_nhdsWithin).exists
      exact ⟨ε, hεpos, fun r hr r' hr' hne => hε (r, r') (Finset.mem_product.2 ⟨hr, hr'⟩) hne⟩
    obtain ⟨U0, hU0, hU0R⟩ := hnear ε0 hε0
    obtain ⟨W, hW, hWU, hWc⟩ := exists_isPreconnected_local_nonvanishing h p hp.isLocalHomeomorph q y0 U0 hU0
    obtain ⟨y1, hy1W, hy1S⟩ : (W ∩ S).Nonempty := mem_closure_iff_nhds.1 (hSd y0) W hW
    obtain ⟨r0, hr0R, hr0⟩ := hU0R y1 ⟨hWU hy1W, hy1S⟩
    have hsame : ∀ y ∈ W ∩ S, ‖b y - r0‖ < ε0 := by
      intro y hy
      obtain ⟨t, htS, ht1, ht2, htc⟩ := hWc y1 hy1W y hy.1 hy1S hy.2
      have huv : Disjoint (Metric.ball r0 ε0) (⋃ r ∈ R.erase r0, Metric.ball r ε0) := by
        refine Set.disjoint_left.2 fun z hzu hzv => ?_
        obtain ⟨r, hr, hzr⟩ := Set.mem_iUnion₂.1 hzv
        obtain ⟨hrne, hrR⟩ := Finset.mem_erase.1 hr
        have h1 := hsep r hrR r0 hr0R hrne
        rw [Metric.mem_ball, dist_eq_norm] at hzu hzr
        have : ‖r - r0‖ ≤ ‖z - r‖ + ‖z - r0‖ := by
          calc ‖r - r0‖ = ‖(z - r0) - (z - r)‖ := by congr 1; ring
            _ ≤ ‖z - r0‖ + ‖z - r‖ := norm_sub_le _ _
            _ = _ := add_comm _ _
        linarith
      have hsub : b '' t ⊆ Metric.ball r0 ε0 ∪ ⋃ r ∈ R.erase r0, Metric.ball r ε0 := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨r, hrR, hr⟩ := hU0R z (htS hz)
        by_cases hrr : r = r0
        · left; rw [Metric.mem_ball, dist_eq_norm, ← hrr]; exact hr
        · right
          exact Set.mem_iUnion₂.2 ⟨r, Finset.mem_erase.2 ⟨hrr, hrR⟩, by rw [Metric.mem_ball, dist_eq_norm]; exact hr⟩
      have hbt := (htc.image b (hb.mono fun z hz => (htS hz).2)).subset_left_of_subset_union
        Metric.isOpen_ball (isOpen_biUnion fun _ _ => Metric.isOpen_ball) huv hsub
        ⟨b y1, ⟨y1, ht1, rfl⟩, by rw [Metric.mem_ball, dist_eq_norm]; exact hr0⟩
      have := hbt ⟨y, ht2, rfl⟩
      rwa [Metric.mem_ball, dist_eq_norm] at this
    refine ⟨r0, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    obtain ⟨U1, hU1, hU1R⟩ := hnear (min ε ε0) (lt_min hε hε0)
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hW, hU1] with y hyW hyU1 hyS
    obtain ⟨r, hrR, hr⟩ := hU1R y ⟨hyU1, hyS⟩
    have h0 := hsame y ⟨hyW, hyS⟩
    have hm1 := min_le_left ε ε0
    have hm2 := min_le_right ε ε0
    have hrr : r = r0 := by
      by_contra hne
      have h1 := hsep r hrR r0 hr0R hne
      have : ‖r - r0‖ ≤ ‖b y - r‖ + ‖b y - r0‖ := by
        calc ‖r - r0‖ = ‖(b y - r0) - (b y - r)‖ := by congr 1; ring
          _ ≤ ‖b y - r0‖ + ‖b y - r‖ := norm_sub_le _ _
          _ = _ := add_comm _ _
      linarith
    rw [hrr] at hr
    rw [dist_eq_norm]; linarith
  have hb'c : Continuous (extendFrom S b) :=
    continuousOn_univ.1 (continuousOn_extendFrom (fun y _ => hSd y) (fun y _ => hlim y))
  have hb'b : ∀ y ∈ S, extendFrom S b y = b y := extendFrom_extends hb
  refine ⟨extendFrom S b, ⟨hb'c, d, N, a, fun y => ?_⟩, hb'b⟩
  have hF : (fun y => extendFrom S b y ^ d + ∑ i, α i y * extendFrom S b y ^ (i : ℕ)) = fun _ => (0 : ℂ) :=
    Continuous.ext_on hSd ((hb'c.pow d).add (continuous_finsetSum _ fun i _ => (hα i).mul (hb'c.pow _)))
      continuous_const (fun y hy => by rw [hb'b y hy]; exact heq y hy)
  exact congr_fun hF y

end NonPolarizableAndCovers

end

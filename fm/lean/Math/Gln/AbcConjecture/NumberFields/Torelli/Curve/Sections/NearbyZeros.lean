import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter Metric
open scoped Topology InnerProductSpace

namespace NearbyTranslateZeros

private theorem eventually_closedBall_subset {z : ℂ} {N : Set ℂ} (hN : N ∈ 𝓝 z) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall z r ⊆ N := by
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  exact (closedBall_subset_ball hr.2).trans hεN

variable [UptoResSum] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W} {n : ℕ} {s : W → ℂ}

private theorem fderiv_family_neg (h : Level Λ n s) (c : Curve Λ) (P : c.C) (e v : W) :
    ∀ᶠ z in 𝓝 (c.pt P), fderiv ℂ (fun p : ℂ × W => hol n s (c.lf P p.1 - p.2)) (z, e) (0, -v) =
      fderiv ℂ (hol n s) (c.lf P z - e) v := by
  filter_upwards [(c.an P).eventually_analyticAt] with z hz
  have h1 : HasFDerivAt (fun p : ℂ × W => c.lf P p.1 - p.2)
      ((fderiv ℂ (c.lf P) z).comp (ContinuousLinearMap.fst ℂ ℂ W) - ContinuousLinearMap.snd ℂ ℂ W)
      (z, e) :=
    (hz.differentiableAt.hasFDerivAt.comp (z, e) hasFDerivAt_fst).sub hasFDerivAt_snd
  have h2 : HasFDerivAt (fun p : ℂ × W => hol n s (c.lf P p.1 - p.2)) _ (z, e) :=
    (h.analytic _).differentiableAt.hasFDerivAt.comp (z, e) h1
  rw [h2.fderiv]
  simp

private theorem eventually_forall_ne_zero [DiscreteTopology Λ] (h : Level Λ n s) (c : Curve Λ) {e : W} {K : Set c.C}
    (hK : IsCompact K) (hne : ∀ Q ∈ K, s (c.x Q - e) ≠ 0) :
    ∀ᶠ y in 𝓝 e, ∀ Q ∈ K, s (c.x Q - y) ≠ 0 := by
  refine hK.eventually_forall_of_forall_eventually fun Q hQ => ?_
  have ht : Tendsto (chartAt ℂ Q) (𝓝 Q) (𝓝 (c.pt Q)) :=
    (chartAt ℂ Q).continuousAt (mem_chart_source ℂ Q)
  have hsrc : ∀ᶠ Q' in 𝓝 Q, c.lf Q (chartAt ℂ Q Q') - c.x Q' ∈ Λ := by
    filter_upwards [ht.eventually ((c.curve_localLift_near Q).mono fun z hz => hz.1),
      (chartAt ℂ Q).open_source.mem_nhds (mem_chart_source ℂ Q)] with Q' h1 h2
    have h3 : c.loc Q (chartAt ℂ Q Q') = Q' := (chartAt ℂ Q).left_inv h2
    rwa [h3] at h1
  have h1 : ContinuousAt (fun p : W × c.C => chartAt ℂ Q p.2) (e, Q) :=
    ((chartAt ℂ Q).continuousAt (mem_chart_source ℂ Q)).comp continuousAt_snd
  have h2 : ContinuousAt (fun p : W × c.C => c.lf Q (chartAt ℂ Q p.2)) (e, Q) :=
    (c.an Q).continuousAt.comp_of_eq h1 rfl
  have hcont : ContinuousAt (fun p : W × c.C => s (c.lf Q (chartAt ℂ Q p.2) - p.1)) (e, Q) :=
    h.continuous.continuousAt.comp (h2.sub continuousAt_fst)
  have hne' : s (c.lf Q (chartAt ℂ Q (e, Q).2) - (e, Q).1) ≠ 0 := hne Q hQ
  filter_upwards [hcont.eventually_ne hne', (continuous_snd.tendsto (e, Q)).eventually hsrc]
    with p hp1 hp2
  intro h0
  have h3 : c.x p.2 - p.1 = (c.lf Q (chartAt ℂ Q p.2) - p.1) + -(c.lf Q (chartAt ℂ Q p.2) - c.x p.2) := by
    abel
  have h4 := h.norm_add (Λ.neg_mem hp2) (c.lf Q (chartAt ℂ Q p.2) - p.1)
  rw [← h3, h0, norm_zero] at h4
  exact hp1 (norm_eq_zero.1 h4.symm)

private theorem zeros_track [DiscreteTopology Λ] (h : Level Λ n s) {c : Curve Λ} {e : W} {Z : Multiset c.C}
    (hZ : c.Zeros n s e Z) {T : Finset c.C} (hT : ∀ P, P ∈ T ↔ P ∈ Z) (O : c.C → Set ℂ)
    (hO : ∀ P, O P ∈ 𝓝 (c.pt P)) :
    ∃ A : c.C → W → Multiset ℂ,
      (∀ P ∈ T, A P e = Multiset.replicate (A P e).card (c.pt P) ∧ A P e ≠ 0) ∧
      (∀ᶠ y in 𝓝 e, c.Zeros n s y (∑ P ∈ T, (A P y).map (c.loc P)) ∧
        ∀ P ∈ T, (A P y).card = (A P e).card ∧ ∀ z ∈ A P y, z ∈ O P) ∧
      ∀ P ∈ T, ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (O P) → AnalyticAt ℂ (fun y => ((A P y).map g).sum) e ∧
        ∀ v, fderiv ℂ (fun y => ((A P y).map g).sum) e v = planeResidue (c.dlog n s e v P * deriv g) (c.pt P) := by
  classical
  obtain ⟨U, hU, hUd⟩ := (T.finite_toSet : (T : Set c.C).Finite).t2_separation
  have hgood : ∀ P, ∃ N : Set ℂ, N ⊆ {z | z ∈ O P ∧ z ∈ (chartAt ℂ P).target ∧ c.loc P z ∈ U P ∧
      AnalyticAt ℂ (c.lf P) z ∧ c.lf P z - c.x (c.loc P z) ∈ Λ} ∧ IsOpen N ∧ c.pt P ∈ N := by
    intro P
    refine mem_nhds_iff.1 ?_
    have hl : Tendsto (c.loc P) (𝓝 (c.pt P)) (𝓝 P) := (c.toSurf.map_loc_nhds P).le
    filter_upwards [hO P, (chartAt ℂ P).open_target.mem_nhds (c.toSurf.pt_mem P),
      hl.eventually ((hU P).2.mem_nhds (hU P).1), (c.an P).eventually_analyticAt,
      c.curve_localLift_near P] with z h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5.1⟩
  choose N hNs hNo hNp using hgood
  have hrad : ∀ P, ∃ r : ℝ, ∃ A : W → Multiset ℂ, P ∈ T → 0 < r ∧ closedBall (c.pt P) r ⊆ N P ∧
      A e = Multiset.replicate (Z.count P) (c.pt P) ∧
      (∀ᶠ y in 𝓝 e, (A y).card = Z.count P ∧ (∀ z ∈ A y, z ∈ ball (c.pt P) r) ∧
        ∀ z ∈ closedBall (c.pt P) r,
          analyticOrderAt (fun u => hol n s (c.lf P u - y)) z = ((A y).count z : ℕ)) ∧
      ∀ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall (c.pt P) r) →
        AnalyticAt ℂ (fun y => ((A y).map g).sum) e ∧
        ∀ v, fderiv ℂ (fun y => ((A y).map g).sum) e v =
          -planeResidue (fun z => fderiv ℂ (fun p : ℂ × W => hol n s (c.lf P p.1 - p.2)) (z, e) (0, v) /
            hol n s (c.lf P z - e) * deriv g z) (c.pt P) := by
    intro P
    by_cases hP : P ∈ T
    · have han : AnalyticAt ℂ (fun p : ℂ × W => hol n s (c.lf P p.1 - p.2)) (c.pt P, e) :=
        (h.analytic _).comp
          ((AnalyticAt.comp (f := fun p : ℂ × W => p.1) (x := (c.pt P, e)) (c.an P) analyticAt_fst).sub
            analyticAt_snd)
      have hd := disc_sum (f := fun p : ℂ × W => hol n s (c.lf P p.1 - p.2)) (m := Z.count P) han (hZ P)
      obtain ⟨r, ⟨hr0, hrN⟩, A, hA⟩ := (((eventually_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi 0).and
        (eventually_closedBall_subset ((hNo P).mem_nhds (hNp P)))).and hd).exists
      exact ⟨r, A, fun _ => ⟨hr0, hrN, hA⟩⟩
    · exact ⟨0, fun _ => 0, fun h' => absurd h' hP⟩
  choose r A hA using hrad
  refine ⟨A, fun P hP => ?_, ?_, fun P hP g hg => ?_⟩
  · obtain ⟨-, -, hAe, -, -⟩ := hA P hP
    have hc : 0 < Z.count P := Multiset.count_pos.2 ((hT P).1 hP)
    refine ⟨by rw [hAe, Multiset.card_replicate], ?_⟩
    rw [hAe]
    intro h0
    have h1 := congrArg Multiset.card h0
    rw [Multiset.card_replicate, Multiset.card_zero] at h1
    omega
  · have hball : ∀ P ∈ T, ball (c.pt P) (r P) ⊆ N P := fun P hP =>
      ball_subset_closedBall.trans (hA P hP).2.1
    have hparam : ∀ P ∈ T, c.Param (c.loc P) (ball (c.pt P) (r P)) := fun P hP =>
      (c.toSurf.param_loc P).mono isOpen_ball fun z hz => (hNs P (hball P hP hz)).2.1
    have hVo : IsOpen (⋃ P ∈ T, c.loc P '' ball (c.pt P) (r P)) :=
      isOpen_biUnion fun P hP => (hparam P hP).isOpen_image
    have hK : ∀ Q ∈ (⋃ P ∈ T, c.loc P '' ball (c.pt P) (r P))ᶜ, s (c.x Q - e) ≠ 0 := by
      intro Q hQ h0
      have hQT : Q ∈ T := (hT Q).2 ((Curve.Zeros.mem_iff h hZ Q).2 h0)
      exact hQ (mem_iUnion₂.2 ⟨Q, hQT, c.pt Q, mem_ball_self (hA Q hQT).1, c.toSurf.loc_pt Q⟩)
    obtain ⟨P₀, hP₀⟩ := (c.exists_zeros h e).1 ⟨Z, hZ⟩
    have hP₀' : ∀ᶠ y in 𝓝 e, s (c.x P₀ - y) ≠ 0 :=
      ((h.continuous.comp (continuous_const.sub continuous_id)).continuousAt (x := e)).eventually_ne hP₀
    filter_upwards [hP₀', eventually_forall_ne_zero h c hVo.isClosed_compl.isCompact hK,
      (eventually_all_finset T).2 fun P hP => (hA P hP).2.2.2.1] with y hy1 hy2 hy3
    obtain ⟨Zy, hZy⟩ := (c.exists_zeros h y).2 ⟨P₀, hy1⟩
    refine ⟨?_, fun P hP => ⟨?_, fun z hz => ?_⟩⟩
    · have hcount : ∀ P ∈ T, ∀ z ∈ ball (c.pt P) (r P), Zy.count (c.loc P z) = (A P y).count z := by
        intro P hP z hz
        have h1 := Curve.Zeros.order h hZy (hparam P hP) hz (y := c.lf P) ?_
        · have h2 : analyticOrderAt (fun u => hol n s (c.lf P u - y)) z = ((A P y).count z : ℕ) :=
            (hy3 P hP).2.2 z (ball_subset_closedBall hz)
          exact_mod_cast h1.symm.trans h2
        · filter_upwards [(hNo P).mem_nhds (hball P hP hz)] with u hu
          exact ⟨(hNs P hu).2.2.2.1.continuousAt, (hNs P hu).2.2.2.2⟩
      have hsum : Zy = ∑ P ∈ T, (A P y).map (c.loc P) := by
        ext Q
        rw [Multiset.count_sum']
        by_cases hQ : Q ∈ ⋃ P ∈ T, c.loc P '' ball (c.pt P) (r P)
        · obtain ⟨P, hP, z, hz, rfl⟩ := mem_iUnion₂.1 hQ
          rw [Finset.sum_eq_single P, hcount P hP z hz, Multiset.count_map,
            Multiset.count_eq_card_filter_eq]
          · congr 1
            refine Multiset.filter_congr fun u hu => ?_
            have hu' := (hy3 P hP).2.1 u hu
            exact ⟨fun e' => congrArg (c.loc P) e', fun e' => (hparam P hP).inj hz hu' e'⟩
          · intro P' hP' hne
            refine Multiset.count_eq_zero.2 fun hm => ?_
            obtain ⟨u, hu, hu'⟩ := Multiset.mem_map.1 hm
            have h1 : c.loc P' u ∈ U P' := (hNs P' (hball P' hP' ((hy3 P' hP').2.1 u hu))).2.2.1
            have h2 : c.loc P z ∈ U P := (hNs P (hball P hP hz)).2.2.1
            rw [hu'] at h1
            exact Set.disjoint_left.1 (hUd hP' hP hne) h1 h2
          · intro hP'
            exact absurd hP hP'
        · rw [Multiset.count_eq_zero.2 fun hm => hy2 Q hQ ((Curve.Zeros.mem_iff h hZy Q).1 hm)]
          refine (Finset.sum_eq_zero fun P hP => Multiset.count_eq_zero.2 fun hm => ?_).symm
          obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hm
          exact hQ (mem_iUnion₂.2 ⟨P, hP, u, (hy3 P hP).2.1 u hu, rfl⟩)
      rw [← hsum]
      exact hZy
    · rw [(hy3 P hP).1, (hA P hP).2.2.1, Multiset.card_replicate]
    · exact (hNs P (hball P hP ((hy3 P hP).2.1 z hz))).1
  · obtain ⟨-, hrN, -, -, hAg⟩ := hA P hP
    obtain ⟨han, hder⟩ := hAg g (hg.mono fun z hz => (hNs P (hrN hz)).1)
    refine ⟨han, fun v => ?_⟩
    have h1 := hder (-v)
    rw [map_neg, neg_inj] at h1
    rw [h1]
    refine planeResidue_congr ?_
    filter_upwards [(fderiv_family_neg h c P e v).filter_mono nhdsWithin_le_nhds] with z hz
    simp only [Pi.mul_apply, Curve.dlog, hz]

end NearbyTranslateZeros

theorem zeroContinuationLemmas_holds : ZeroContinuationLemmasOf := by
  intro _
  constructor
  intro W _ _ _ Λ _ c n s e Z h hZ T hT O hO
  exact NearbyTranslateZeros.zeros_track h hZ hT O hO

end AbcNumberFields.Torelli

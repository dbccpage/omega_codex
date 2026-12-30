import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter Metric Topology
open scoped Manifold InnerProductSpace ComplexConjugate

namespace EmbeddedTorusCurves
variable [UptoLift]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W} [DiscreteTopology Λ]

omit [UptoLift] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] in
private lemma exists_ball_eq {a : W} (ha : a ∈ Λ) : ∃ ε > 0, ∀ μ ∈ Λ, ‖μ - a‖ < ε → μ = a := by
  have ho : IsOpen ({⟨a, ha⟩} : Set Λ) := isOpen_discrete _
  obtain ⟨t, ht, hpre⟩ := isOpen_induced_iff.1 ho
  have hat : a ∈ t := by
    have : (⟨a, ha⟩ : Λ) ∈ ((↑) : Λ → W) ⁻¹' t := by rw [hpre]; rfl
    exact this
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ht a hat
  refine ⟨ε, hε, fun μ hμ hd => ?_⟩
  have : (⟨μ, hμ⟩ : Λ) ∈ ((↑) : Λ → W) ⁻¹' t := hb (by simpa [dist_eq_norm] using hd)
  rw [hpre] at this
  simpa using congrArg Subtype.val this

omit [UptoLift] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] in
private lemma eventually_eq_of_mem {α : Type*} {l : Filter α} {F : α → W} {a : W} (ha : a ∈ Λ)
    (hF : Tendsto F l (𝓝 a)) (hm : ∀ᶠ u in l, F u ∈ Λ) : ∀ᶠ u in l, F u = a := by
  obtain ⟨ε, hε, hb⟩ := exists_ball_eq ha
  filter_upwards [hm, hF (ball_mem_nhds a hε)] with u h1 h2
  exact hb _ h1 (by simpa [dist_eq_norm] using h2)

private lemma isInducing_mk (c : Curve Λ) (h : c.Emb) : IsInducing fun P => (c.x P : W ⧸ Λ) := by
  refine ((Curve.continuous_mk c).isClosedEmbedding fun P Q e => h.1 P Q ?_).isInducing
  have := Λ.neg_mem (QuotientAddGroup.eq.1 e)
  rwa [neg_add_eq_sub, neg_sub] at this

omit [UptoLift] [FiniteDimensional ℂ W] [DiscreteTopology Λ] in
private lemma exists_coord (c : Curve Λ) (P : c.C) (hv : c.vel P ≠ 0) :
    ∃ k : ℂ → ℂ, AnalyticAt ℂ k ⟪c.vel P, c.x P⟫_ℂ ∧ k ⟪c.vel P, c.x P⟫_ℂ = c.pt P ∧
      ∀ᶠ w in 𝓝 (c.pt P), k ⟪c.vel P, c.lf P w⟫_ℂ = w := by
  set v := c.vel P with hvdef
  set X : c.C → ℂ := fun Q => ⟪v, c.lf P (chartAt ℂ P Q)⟫_ℂ with hX
  have hXP : X P = ⟪v, c.x P⟫_ℂ := rfl
  have htgt : ∀ᶠ u in 𝓝 (c.pt P), u ∈ (chartAt ℂ P).target :=
    (chartAt ℂ P).open_target.mem_nhds (Surf.pt_mem P)
  have hrd : c.rd 0 0 X P =ᶠ[𝓝 (c.pt P)] fun u => ⟪v, c.lf P u⟫_ℂ := by
    rw [Surf.chartCoeff_type_zero_zero]
    filter_upwards [htgt] with u hu
    simp only [hX, Surf.loc, (chartAt ℂ P).right_inv hu]
  have han : AnalyticAt ℂ (fun u => ⟪v, c.lf P u⟫_ℂ) (c.pt P) :=
    ((innerSL ℂ v).analyticAt _).comp (c.an P)
  have hhol : c.HolAt 0 X P := han.congr hrd.symm
  have hdel : c.del 0 X P ≠ 0 := by
    have hd : HasDerivAt (fun u => ⟪v, c.lf P u⟫_ℂ) ⟪v, v⟫_ℂ (c.pt P) := by
      have := (innerSL ℂ v).hasFDerivAt.comp_hasDerivAt (c.pt P)
        (c.an P).differentiableAt.hasDerivAt
      simpa [hvdef, Curve.vel, Function.comp_def] using this
    rw [Surf.del, wirtingerDz_congr hrd, dz_eq_deriv_of_holomorphic han.differentiableAt, hd.deriv]
    exact inner_self_ne_zero.2 hv
  obtain ⟨ψ, U, hψ, hXU, hψX, hinv⟩ := Surf.exists_param hhol hdel
  rw [← hXP]
  refine ⟨chartAt ℂ P ∘ ψ, hψ.analyticAt_chart_comp_param hXU (by rw [hψX]; exact mem_chart_source ℂ P), ?_, ?_⟩
  · simp only [Function.comp_apply, hψX]
    rfl
  have hopen : ψ '' U ∈ 𝓝 P := hψ.isOpen_image.mem_nhds ⟨X P, hXU, hψX⟩
  have hloc : ∀ᶠ w in 𝓝 (c.pt P), c.loc P w ∈ ψ '' U := (Surf.map_loc_nhds P).le hopen
  filter_upwards [htgt, hloc] with w hw hw'
  obtain ⟨z, hz, hzw⟩ := hw'
  have h1 : X (c.loc P w) = ⟪v, c.lf P w⟫_ℂ := by
    simp only [hX, Surf.loc, (chartAt ℂ P).right_inv hw]
  have h2 : X (ψ z) = z := (hinv z hz).1
  rw [hzw] at h2
  have e : ⟪v, c.lf P w⟫_ℂ = z := h1.symm.trans h2
  show chartAt ℂ P (ψ _) = w
  rw [e, hzw]
  exact (chartAt ℂ P).right_inv hw

private lemma param {U : Set ℂ} {c : Curve Λ} (h : c.Emb) {y : ℂ → W} (hU : IsOpen U)
    (ha : AnalyticOnNhd ℂ y U) (hm : MapsTo y U c.image) (hi : ∀ u ∈ U, ∀ v ∈ U, y u - y v ∈ Λ → u = v) :
    ∃ ψ, c.Param ψ U ∧ ∀ u ∈ U, y u - c.x (ψ u) ∈ Λ := by
  classical
  let ψ : ℂ → c.C := fun u => Classical.epsilon fun P => y u - c.x P ∈ Λ
  have hψ : ∀ u ∈ U, y u - c.x (ψ u) ∈ Λ := fun u hu => Classical.epsilon_spec (hm hu)
  have hcont : ContinuousOn ψ U := by
    refine (isInducing_mk c h).continuousOn_iff.2 ?_
    refine ((QuotientAddGroup.continuous_mk (N := Λ)).comp_continuousOn
      ha.continuousOn).congr fun u hu => ?_
    simp only [Function.comp_apply]
    exact QuotientAddGroup.eq.2 (by rw [neg_add_eq_sub]; exact hψ u hu)
  refine ⟨ψ, ⟨hU, fun u hu v hv e => hi u hu v hv ?_, hcont, fun z hz => ?_⟩, hψ⟩
  · have := Λ.sub_mem (hψ u hu) (hψ v hv)
    rwa [e, sub_sub_sub_cancel_right] at this
  set P := ψ z with hP
  have hψz : ContinuousAt ψ z := hcont.continuousAt (hU.mem_nhds hz)
  have hsrc : ∀ᶠ u in 𝓝 z, ψ u ∈ (chartAt ℂ P).source :=
    hψz.preimage_mem_nhds ((chartAt ℂ P).open_source.mem_nhds (mem_chart_source ℂ P))
  have ht : Tendsto (chartAt ℂ P ∘ ψ) (𝓝 z) (𝓝 (c.pt P)) :=
    ((chartAt ℂ P).continuousAt (mem_chart_source ℂ P)).tendsto.comp hψz
  have hD : Tendsto (fun u => y u - c.lf P ((chartAt ℂ P ∘ ψ) u)) (𝓝 z) (𝓝 (y z - c.x P)) :=
    (ha z hz).continuousAt.tendsto.sub ((c.an P).continuousAt.tendsto.comp ht)
  have hmem : ∀ᶠ u in 𝓝 z, y u - c.lf P ((chartAt ℂ P ∘ ψ) u) ∈ Λ := by
    filter_upwards [ht.eventually (c.curve_localLift_near P), hsrc, hU.mem_nhds hz] with u h1 h2 h3
    have e : c.loc P ((chartAt ℂ P ∘ ψ) u) = ψ u := (chartAt ℂ P).left_inv h2
    rw [e] at h1
    have := Λ.sub_mem (hψ u h3) h1.1
    rwa [sub_sub_sub_cancel_right] at this
  have hev := eventually_eq_of_mem (hψ z hz) hD hmem
  obtain ⟨k, hka, -, hk⟩ := exists_coord c P (h.2 P)
  have hG : AnalyticAt ℂ (fun u => ⟪c.vel P, y u - (y z - c.x P)⟫_ℂ) z :=
    ((innerSL ℂ (c.vel P)).analyticAt _).comp ((ha z hz).sub analyticAt_const)
  have hG0 : ⟪c.vel P, y z - (y z - c.x P)⟫_ℂ = ⟪c.vel P, c.x P⟫_ℂ := by rw [sub_sub_cancel]
  refine (AnalyticAt.comp_of_eq hka hG hG0).congr ?_
  filter_upwards [hev, ht.eventually hk] with u h1 h2
  simp only [Function.comp_apply] at h1 h2 ⊢
  rw [← h1, sub_sub_cancel]
  exact h2

omit [UptoLift] [FiniteDimensional ℂ W] [DiscreteTopology Λ] in
private lemma mem_image_of_sub {c : Curve Λ} {y y' : W} (hy : y ∈ c.image) (h : y' - y ∈ Λ) :
    y' ∈ c.image := by
  obtain ⟨Q, hQ⟩ := hy
  exact ⟨Q, by simpa using Λ.add_mem h hQ⟩

private lemma finite_or_subset (c : Curve Λ) {c' : Curve Λ} (h : c'.Emb) :
    {P | c.x P ∈ c'.image}.Finite ∨ c.image ⊆ c'.image := by
  set T := {P | c.x P ∈ c'.image} with hT
  have loc_iff : ∀ P, ∀ᶠ z in 𝓝 (c.pt P), (c.loc P z ∈ T ↔ c.lf P z ∈ c'.image) := by
    intro P
    filter_upwards [c.curve_localLift_near P] with z hz
    constructor
    · intro hm
      exact mem_image_of_sub hm (by simpa using hz.1)
    · intro hm
      exact mem_image_of_sub hm (by simpa using Λ.neg_mem hz.1)
  have key : ∀ P, ∃ f : ℂ → ℂ, AnalyticAt ℂ f (c.pt P) ∧
      ∀ᶠ u in 𝓝 (c.pt P), c.loc P u ∈ T ↔ f u = 0 := by
    intro P
    by_cases hP : c.x P ∈ c'.image
    swap
    · refine ⟨fun _ => 1, analyticAt_const, ?_⟩
      have hc : ∀ᶠ z in 𝓝 (c.pt P), c.lf P z ∈ (c'.image)ᶜ :=
        (c.an P).continuousAt.preimage_mem_nhds ((Curve.isClosed_image c').isOpen_compl.mem_nhds hP)
      filter_upwards [hc, loc_iff P] with z hz hz'
      rw [hz']
      simpa using hz
    obtain ⟨Q, hQ⟩ := hP
    set l := c.x P - c'.x Q with hl
    obtain ⟨ε, hε, hball⟩ := exists_ball_eq hQ
    obtain ⟨k, hka, hk0, hk⟩ := exists_coord c' Q (h.2 Q)
    set v := c'.vel Q with hv
    set F : ℂ → W := fun z => c.lf P z - l - c'.lf Q (k ⟪v, c.lf P z - l⟫_ℂ) with hF
    have hin : AnalyticAt ℂ (fun z => ⟪v, c.lf P z - l⟫_ℂ) (c.pt P) :=
      ((innerSL ℂ v).analyticAt _).comp ((c.an P).sub analyticAt_const)
    have hin0 : ⟪v, c.lf P (c.pt P) - l⟫_ℂ = ⟪v, c'.x Q⟫_ℂ := by
      congr 1
      simp [hl, Curve.x]
    have hw : AnalyticAt ℂ (fun z => k ⟪v, c.lf P z - l⟫_ℂ) (c.pt P) :=
      AnalyticAt.comp_of_eq hka hin hin0
    have hw0 : k ⟪v, c.lf P (c.pt P) - l⟫_ℂ = c'.pt Q := by rw [hin0, hk0]
    have hFa : AnalyticAt ℂ F (c.pt P) :=
      ((c.an P).sub analyticAt_const).sub (AnalyticAt.comp_of_eq (c'.an Q) hw hw0)
    have hwt : Tendsto (fun z => k ⟪v, c.lf P z - l⟫_ℂ) (𝓝 (c.pt P)) (𝓝 (c'.pt Q)) := by
      have := hw.continuousAt.tendsto
      rwa [hw0] at this
    have hev : ∀ᶠ w in 𝓝 (c'.pt Q), ‖c'.lf Q w - c'.x Q‖ < ε / 2 ∧ k ⟪v, c'.lf Q w⟫_ℂ = w ∧
        c'.lf Q w - c'.x (c'.loc Q w) ∈ Λ := by
      have h1 : ∀ᶠ w in 𝓝 (c'.pt Q), c'.lf Q w ∈ ball (c'.x Q) (ε / 2) :=
        (c'.an Q).continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos hε))
      filter_upwards [h1, hk, c'.curve_localLift_near Q] with w h1 h2 h3
      exact ⟨by simpa [dist_eq_norm] using h1, h2, h3.1⟩
    obtain ⟨V, hVp, hVo, hQV⟩ := _root_.eventually_nhds_iff.1 hev
    set N := (chartAt ℂ Q).source ∩ chartAt ℂ Q ⁻¹' V with hN
    have hNo : IsOpen N := (chartAt ℂ Q).continuousOn.isOpen_inter_preimage (chartAt ℂ Q).open_source hVo
    have hQN : Q ∈ N := ⟨mem_chart_source ℂ Q, hQV⟩
    have hK : IsClosed ((fun R => (c'.x R : W ⧸ Λ)) '' Nᶜ) :=
      (hNo.isClosed_compl.isCompact.image (Curve.continuous_mk c')).isClosed
    have hPK : (c.x P : W ⧸ Λ) ∉ (fun R => (c'.x R : W ⧸ Λ)) '' Nᶜ := by
      rintro ⟨R, hR, hRe⟩
      apply hR
      have : c'.x R - c'.x Q ∈ Λ := by
        have h2 := (QuotientAddGroup.eq).1 hRe
        have := Λ.add_mem (Λ.neg_mem h2) hQ
        convert this using 1
        simp only [hl]; abel
      rw [h.1 R Q this]
      exact hQN
    have hqt : Tendsto (fun z => (c.x (c.loc P z) : W ⧸ Λ)) (𝓝 (c.pt P)) (𝓝 (c.x P : W ⧸ Λ)) := by
      have h1 := (Curve.continuous_mk c).tendsto P
      have h2 : Tendsto (c.loc P) (𝓝 (c.pt P)) (𝓝 P) := (c.map_loc_nhds P).le
      exact h1.comp h2
    have hfar : ∀ᶠ z in 𝓝 (c.pt P), (c.x (c.loc P z) : W ⧸ Λ) ∉ (fun R => (c'.x R : W ⧸ Λ)) '' Nᶜ :=
      hqt (hK.isOpen_compl.mem_nhds hPK)
    have hnear : ∀ᶠ z in 𝓝 (c.pt P), c.lf P z ∈ ball (c.x P) (ε / 2) :=
      (c.an P).continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos hε))
    have hglue : ∀ᶠ z in 𝓝 (c.pt P), c'.lf Q (k ⟪v, c.lf P z - l⟫_ℂ) -
        c'.x (c'.loc Q (k ⟪v, c.lf P z - l⟫_ℂ)) ∈ Λ :=
      hwt.eventually (c'.curve_localLift_near Q |>.mono fun w hw => hw.1)
    have equiv : ∀ᶠ z in 𝓝 (c.pt P), (c.loc P z ∈ T ↔ F z = 0) := by
      filter_upwards [loc_iff P, hfar, hnear, c.curve_localLift_near P, hglue] with z hz hzf hzn hzl hzg
      rw [hz]
      constructor
      · rintro ⟨R, hR⟩
        have hR' : c.x (c.loc P z) - c'.x R ∈ Λ := by simpa using Λ.add_mem (Λ.neg_mem hzl.1) hR
        have hRN : R ∈ N := by
          by_contra hRN
          apply hzf
          refine ⟨R, hRN, ?_⟩
          refine (QuotientAddGroup.eq).2 ?_
          rw [neg_add_eq_sub]; exact hR'
        obtain ⟨hRs, hRV⟩ := hRN
        obtain ⟨hb, hkw, hg⟩ := hVp _ hRV
        have hlocR : c'.loc Q (chartAt ℂ Q R) = R := (chartAt ℂ Q).left_inv hRs
        rw [hlocR] at hg
        set w := chartAt ℂ Q R
        have hD : c.lf P z - c'.lf Q w ∈ Λ := by
          have := Λ.sub_mem (Λ.add_mem hzl.1 hR') hg
          convert this using 1
          abel
        have hDl : c.lf P z - c'.lf Q w = l := by
          refine hball _ hD ?_
          have e1 : c.lf P z - c'.lf Q w - l = (c.lf P z - c.x P) - (c'.lf Q w - c'.x Q) := by
            simp only [hl]; abel
          rw [e1]
          calc ‖(c.lf P z - c.x P) - (c'.lf Q w - c'.x Q)‖
              ≤ ‖c.lf P z - c.x P‖ + ‖c'.lf Q w - c'.x Q‖ := norm_sub_le _ _
            _ < ε / 2 + ε / 2 := by
                gcongr
                simpa [dist_eq_norm] using hzn
            _ = ε := by ring
        have e2 : c.lf P z - l = c'.lf Q w := by rw [← hDl]; abel
        simp only [hF, e2, hkw, sub_self]
      · intro h0
        have e2 : c.lf P z - l = c'.lf Q (k ⟪v, c.lf P z - l⟫_ℂ) := sub_eq_zero.1 h0
        refine ⟨c'.loc Q (k ⟪v, c.lf P z - l⟫_ℂ), ?_⟩
        have := Λ.add_mem hQ hzg
        rw [← e2] at this
        convert this using 1
        simp only [hl]; abel
    rcases hFa.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · refine ⟨fun _ => 0, analyticAt_const, ?_⟩
      filter_upwards [h0, equiv] with z hz he
      rw [he]
      simpa using hz
    · refine ⟨fun u => u - c.pt P, analyticAt_id.sub analyticAt_const, ?_⟩
      filter_upwards [eventually_nhdsWithin_iff.1 hne, equiv] with u hu he
      by_cases hu0 : u = c.pt P
      · subst hu0
        simp only [sub_self, iff_true, c.loc_pt]
        exact ⟨Q, hQ⟩
      · rw [he]
        simp only [sub_eq_zero.not.mpr hu0, iff_false] 
        exact hu hu0
  rcases Surf.finite_or_univ key with hf | hu
  · exact Or.inl hf
  · refine Or.inr ?_
    rintro y ⟨P, hP⟩
    have : P ∈ T := hu ▸ mem_univ P
    exact mem_image_of_sub this hP

private lemma param_comp {c c' : Curve Λ} (h : c.Emb) (h' : c'.Emb) {σ : c.C → c'.C}
    (hσ : Continuous σ) (hinj : Function.Injective σ) (hx : ∀ P, c'.x (σ P) - c.x P ∈ Λ)
    {ψ : ℂ → c.C} {U : Set ℂ} (hψ : c.Param ψ U) : c'.Param (σ ∘ ψ) U := by
  refine ⟨hψ.isOpen, fun u hu v hv e => hψ.inj hu hv (hinj e), hσ.comp_continuousOn hψ.cont,
    fun z hz => ?_⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hψ.isOpen z hz
  have hb : c.Param ψ (ball z r) := hψ.mono isOpen_ball hrU
  obtain ⟨y, -, hy⟩ := Curve.exists_lift c hb
  have hy' : ∀ u ∈ ball z r, y u - c'.x (σ (ψ u)) ∈ Λ := fun u hu => by
    have := Λ.sub_mem (hy u hu).2.1 (hx (ψ u))
    rwa [sub_sub_sub_cancel_right] at this
  obtain ⟨ψ', hψ', hyψ'⟩ := param h' (y := y) isOpen_ball (fun u hu => (hy u hu).1)
    (fun u hu => ⟨σ (ψ u), hy' u hu⟩) (fun u hu v hv e => by
      refine hψ.inj (hrU hu) (hrU hv) (h.1 _ _ ?_)
      have := Λ.add_mem (Λ.sub_mem (hy v hv).2.1 (hy u hu).2.1) e
      convert this using 1
      abel)
  have heq : ∀ u ∈ ball z r, ψ' u = σ (ψ u) := fun u hu => h'.1 _ _ (by
    have := Λ.sub_mem (hy' u hu) (hyψ' u hu)
    rwa [sub_sub_sub_cancel_left] at this)
  have hz' := hψ'.an z (mem_ball_self hr)
  rw [heq z (mem_ball_self hr)] at hz'
  refine hz'.congr ?_
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with u hu
  simp only [Function.comp_apply, heq u hu]

private lemma iso {c c' : Curve Λ} (h : c.Emb) (h' : c'.Emb) (e : c.image = c'.image) :
    ∃ σ : c.C ≃ₜ c'.C,
    c.IsIso c'.toSurf σ ∧ (∀ P, c'.x (σ P) - c.x P ∈ Λ) ∧ (∀ w, c.back c'.toSurf σ 1 0 (c'.form w) = c.form w) ∧
      c.back c'.toSurf σ 1 1 c'.mu = c.mu := by
  classical
  have hf : ∀ P, ∃ Q, c'.x Q - c.x P ∈ Λ := fun P => by
    have : c.x P ∈ c'.image := e ▸ ⟨P, by simp⟩
    obtain ⟨Q, hQ⟩ := this
    exact ⟨Q, by simpa using Λ.neg_mem hQ⟩
  have hg : ∀ Q, ∃ P, c.x P - c'.x Q ∈ Λ := fun Q => by
    have : c'.x Q ∈ c.image := e.symm ▸ ⟨Q, by simp⟩
    obtain ⟨P, hP⟩ := this
    exact ⟨P, by simpa using Λ.neg_mem hP⟩
  choose f hf using hf
  choose g hg using hg
  have hfg : ∀ Q, f (g Q) = Q := fun Q => h'.1 _ _ (by
    have := Λ.add_mem (hf (g Q)) (hg Q)
    rwa [sub_add_sub_cancel] at this)
  have hgf : ∀ P, g (f P) = P := fun P => h.1 _ _ (by
    have := Λ.add_mem (hg (f P)) (hf P)
    rwa [sub_add_sub_cancel] at this)
  have hfc : Continuous f := by
    refine (isInducing_mk c' h').continuous_iff.2 ((Curve.continuous_mk c).congr fun P => ?_)
    simp only [Function.comp_apply]
    exact QuotientAddGroup.eq.2 (by rw [neg_add_eq_sub]; exact hf P)
  have hgc : Continuous g := by
    refine (isInducing_mk c h).continuous_iff.2 ((Curve.continuous_mk c').congr fun Q => ?_)
    simp only [Function.comp_apply]
    exact QuotientAddGroup.eq.2 (by rw [neg_add_eq_sub]; exact hg Q)
  let σ : c.C ≃ₜ c'.C :=
    { toFun := f, invFun := g, left_inv := hgf, right_inv := hfg,
      continuous_toFun := hfc, continuous_invFun := hgc }
  have hσ : c.IsIso c'.toSurf σ :=
    ⟨fun ψ U hψ => param_comp h h' hfc σ.injective hf hψ,
      fun ψ U hψ => param_comp h' h hgc σ.symm.injective hg hψ⟩
  have hvel : ∀ P, c.vel P = c'.jac (σ ∘ c.loc P) (c.pt P) • c'.vel (σ P) := fun P => by
    have hp := hσ.fwd _ _ (Surf.param_loc P)
    have hy : ∀ᶠ u in 𝓝 (c.pt P), ContinuousAt (c.lf P) u ∧ c.lf P u - c'.x ((σ ∘ c.loc P) u) ∈ Λ := by
      filter_upwards [(c.an P).eventually_analyticAt, c.curve_localLift_near P] with u h1 h2
      refine ⟨h1.continuousAt, ?_⟩
      have := Λ.sub_mem h2.1 (hf (c.loc P u))
      rwa [sub_sub_sub_cancel_right] at this
    have := (Curve.lift_analytic c' hp (Surf.pt_mem P) hy).2
    simp only [Function.comp_apply, Surf.loc_pt] at this
    exact this
  refine ⟨σ, hσ, hf, fun w => funext fun P => ?_, funext fun P => ?_⟩
  · simp only [Surf.back, Surf.pull, Function.comp_apply, Surf.loc_pt, zpow_one, zpow_zero, mul_one,
      Curve.form, hvel P, inner_smul_right]
    ring
  · simp only [Surf.back, Surf.pull, Function.comp_apply, Surf.loc_pt, zpow_one, Curve.mu, hvel P,
      norm_smul]
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring

end EmbeddedTorusCurves

theorem curveEmbeddingLemmas_holds : CurveEmbeddingLemmasOf := by
  intro _
  exact ⟨EmbeddedTorusCurves.param, EmbeddedTorusCurves.finite_or_subset, EmbeddedTorusCurves.iso⟩

end AbcNumberFields.Torelli

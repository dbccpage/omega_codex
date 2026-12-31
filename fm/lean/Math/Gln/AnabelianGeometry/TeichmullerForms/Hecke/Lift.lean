import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Disc
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Rueckert
import Gln.ZilberPink.Siegel.WeaklySpecial.LocalFiniteness

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology Metric Set
open scoped Matrix.Norms.Elementwise

namespace Lift

section topology
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem exists_closure_mem_nhds [BaireSpace Y] {ι : Type*} [Countable ι] {A : ι → Set Y} {y : Y}
    (h : ⋃ i, A i ∈ 𝓝 y) : ∃ i, ∃ z ∈ A i, closure (A i) ∈ 𝓝 z := by
  by_contra! hA
  refine not_isMeagre_of_isOpen isOpen_interior ⟨y, mem_interior_iff_mem_nhds.2 h⟩
    ((isMeagre_iUnion (f := A) fun i => IsNowhereDense.isMeagre ?_).mono interior_subset)
  refine eq_empty_of_forall_notMem fun w hw => ?_
  obtain ⟨z, hz, hzA⟩ := _root_.mem_closure_iff.1 (interior_subset hw) _ isOpen_interior hw
  exact hA i z hzA (mem_interior_iff_mem_nhds.1 hz)

theorem exists_section [CompactSpace X] [T2Space X] [T2Space Y] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace Y] {R : Set (X × Y)} (hR : IsClosed R) (hne : R.Nonempty)
    (h : ∀ q ∈ R, ∃ r : Y → X, Tendsto r (𝓝 q.2) (𝓝 q.1) ∧ (∀ᶠ y in 𝓝 q.2, (r y, y) ∈ R) ∧
      ∀ᶠ p in 𝓝 q, p ∈ R → p.1 = r p.2) : ∃ φ : Y → X, Continuous φ ∧ ∀ y, (φ y, y) ∈ R := by
  let π : R → Y := fun q => q.1.2
  have hp : IsProperMap π := isProperMap_snd_of_compactSpace.restrict hR
  have ho : IsOpenMap π := .of_nhds_le fun q V hV => by
    obtain ⟨r, hr, hm, -⟩ := h q q.2
    obtain ⟨W, hW, hWV⟩ := (mem_nhds_subtype _ _ _).1 (mem_map.1 hV)
    filter_upwards [hm, hr.prodMk_nhds tendsto_id hW] with y hy hyW
    exact hWV (a := ⟨_, hy⟩) hyW
  have hl : IsLocalHomeomorph π := isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun q => by
    obtain ⟨r, -, -, hr⟩ := h q q.2
    obtain ⟨V, hV, hVo, hq⟩ := _root_.eventually_nhds_iff.1 ((continuous_subtype_val.tendsto q).eventually hr)
    refine ⟨V, hVo.mem_nhds hq, .of_continuous_injective_isOpenMap
      (hp.continuous.comp continuous_subtype_val) (fun a b e => ?_) (ho.domRestrict hVo)⟩
    exact Subtype.ext <| Subtype.ext <|
      Prod.ext ((hV _ a.2 a.1.2).trans ((congrArg r e).trans (hV _ b.2 b.1.2).symm)) e
  have hl' : ∀ q : R, ∃ e : OpenPartialHomeomorph R Y, q ∈ e.source ∧ e = π :=
    fun q => (hl q).imp fun _ e => ⟨e.1, e.2.symm⟩
  have hc : IsCoveringMap π := fun y => hp.isClosedMap.isEvenlyCovered_of_openPartialHomeomorph
    ((hp.isCompact_preimage isCompact_singleton).finite
      (.of_openPartialHomeomorph π subset_rfl fun q _ => hl' q)) fun q _ => hl' q
  obtain ⟨q, hq⟩ := hne
  obtain ⟨F, ⟨-, hF⟩, -⟩ := hc.existsUnique_continuousMap_lifts (.id Y) q.2 ⟨q, hq⟩ rfl
  refine ⟨fun y => (F y).1.1, by fun_prop, fun y => ?_⟩
  have : (F y).1 = ((F y).1.1, y) := Prod.ext rfl (congrFun hF y)
  exact this ▸ (F y).2

end topology

variable {g : ℕ} {𝔩 : Lie g} {σ : Pt g} {D : Set (Pt g)}

def boundedDomain (𝔩 : Lie g) (σ : Pt g) : Set (slice 𝔩 σ) := {s | s.1 ∈ disc σ}

theorem isOpen_boundedDomain (h : Nor 𝔩 σ) : IsOpen (boundedDomain 𝔩 σ) := by
  obtain ⟨O, hO, e⟩ := (L6_holds g σ h.1).2.2.2.2.1
  have : boundedDomain 𝔩 σ = Subtype.val ⁻¹' O := by
    ext s
    simp [boundedDomain, e, ((Disc.mem_slice h).1 s.2).1]
  exact this ▸ hO.preimage continuous_subtype_val

theorem continuousSMul_slice (𝔩 : Lie g) (σ : Pt g) : ContinuousSMul ℝ (slice 𝔩 σ) :=
  IsInducing.subtypeVal.continuousSMul (N := ℝ) continuous_id rfl

theorem convex_boundedDomain (h : Nor 𝔩 σ) : Convex ℝ (boundedDomain 𝔩 σ) :=
  fun _ hs _ ht _ _ ha hb hab => (L6_holds g σ h.1).2.2.2.1 hs ht ha hb hab

theorem siegelChartInverse_zero (h : σ ∈ siegel g) : 0 ∈ disc σ ∧ siegelChartInverse σ 0 = σ :=
  (L6_holds g σ h).2.2.1 ▸ (L6_holds g σ h).1 σ h

theorem siegelChartInverse_mem_weaklySpecial (h : Nor 𝔩 σ) {s : Pt g} (hs : s ∈ slice 𝔩 σ) (hd : s ∈ disc σ) :
    siegelChartInverse σ s ∈ ws 𝔩 σ := by
  obtain ⟨h1, h2, -⟩ := (L6_holds g σ h.1).2.1 s hd
  rwa [L8_holds g 𝔩 σ h _ h1, h2]

def harishChandra (h : Nor 𝔩 σ) : boundedDomain 𝔩 σ ≃ₜ ws 𝔩 σ where
  toFun s := ⟨siegelChartInverse σ s.1.1, siegelChartInverse_mem_weaklySpecial h s.1.2 s.2⟩
  invFun τ := ⟨⟨co σ τ, (L8_holds g 𝔩 σ h _ τ.2.1).1 τ.2⟩, ((L6_holds g σ h.1).1 _ τ.2.1).1⟩
  left_inv s := Subtype.ext <| Subtype.ext ((L6_holds g σ h.1).2.1 _ s.2).2.1
  right_inv τ := Subtype.ext ((L6_holds g σ h.1).1 _ τ.2.1).2
  continuous_toFun := ((L6_holds g σ h.1).2.2.2.2.2.2.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) fun s : boundedDomain 𝔩 σ => s.2).subtype_mk _
  continuous_invFun := (((L6_holds g σ h.1).2.2.2.2.2.1.comp_continuous
    continuous_subtype_val fun τ : ws 𝔩 σ => τ.2.1).subtype_mk _).subtype_mk _

theorem map_siegelChartInverse_nhds (h : Nor 𝔩 σ) {s : slice 𝔩 σ} (hs : s ∈ boundedDomain 𝔩 σ) :
    map (fun s : slice 𝔩 σ => siegelChartInverse σ s) (𝓝 s) = 𝓝[ws 𝔩 σ] siegelChartInverse σ s := by
  have := map_nhds_subtype_val (harishChandra h ⟨s, hs⟩)
  rw [← (harishChandra h).map_nhds_eq] at this
  rw [← (isOpen_boundedDomain h).isOpenEmbedding_subtypeVal.map_nhds_eq ⟨s, hs⟩]
  exact this

theorem map_siegelChartInverse_nhds_zero (h : Nor 𝔩 σ) :
    map (fun s : slice 𝔩 σ => siegelChartInverse σ s) (𝓝 0) = 𝓝[ws 𝔩 σ] σ := by
  rw [map_siegelChartInverse_nhds h (s := 0) (siegelChartInverse_zero h.1).1, Submodule.coe_zero, (siegelChartInverse_zero h.1).2]

theorem analyticAt_siegelChartInverse_slice (h : σ ∈ siegel g) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Pt g → E} (hF : AnalyticAt ℂ F σ) : AnalyticAt ℂ (fun s : slice 𝔩 σ => F (siegelChartInverse σ s)) 0 :=
  (hF.comp_of_eq (analyticAt_siegelChartInverse h (siegelChartInverse_zero h).1) (siegelChartInverse_zero h).2).comp_of_eq
    ((slice 𝔩 σ).subtypeL.analyticAt 0) rfl

theorem tendsto_line (h : Nor 𝔩 σ) {B : Pt g} (hB : B ∈ slice 𝔩 σ) :
    Tendsto (fun s : ℂ => siegelChartInverse σ (s • B)) (𝓝 0) (𝓝[ws 𝔩 σ] σ) := by
  have hl : Tendsto (fun s : ℂ => s • (⟨B, hB⟩ : slice 𝔩 σ)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (zero_smul _ _)
  have hu : Tendsto (fun s : slice 𝔩 σ => siegelChartInverse σ s) (𝓝 0) (𝓝[ws 𝔩 σ] σ) := (map_siegelChartInverse_nhds_zero h).le
  simpa only [Function.comp_def, Submodule.coe_smul] using hu.comp hl

theorem eventually_eq_zero_of_lines (h : Nor 𝔩 σ) {F : Pt g → ℂ} (hF : AnalyticAt ℂ F σ)
    (hz : ∀ B ∈ slice 𝔩 σ, ∀ᶠ s in 𝓝 (0 : ℂ), F (siegelChartInverse σ (s • B)) = 0) : ∀ᶠ τ in 𝓝[ws 𝔩 σ] σ, F τ = 0 := by
  rw [← map_siegelChartInverse_nhds_zero h, eventually_map]
  exact Rueckert.eventually_eq_zero_of_lines (analyticAt_siegelChartInverse_slice (𝔩 := 𝔩) h.1 hF) fun B => by
    simpa using hz B B.2

def IsWeaklySpecial (D : Set (Pt g)) : Prop := ∃ 𝔩 σ, Nor 𝔩 σ ∧ D = ws 𝔩 σ

theorem exists_translate (h : Nor 𝔩 σ) (γ : Sp g) :
    ∃ 𝔩' σ', Nor 𝔩' σ' ∧ act γ.1 '' ws 𝔩 σ = ws 𝔩' σ' ∧ md 𝔩' σ' = md 𝔩 σ := by
  obtain ⟨h1, -, h3⟩ := lieTransportOfStructure_holds g _ ((L2_holds g).2.1 γ).1
  obtain ⟨𝔩', hc⟩ := h1 𝔩
  obtain ⟨hn, -, -, he⟩ := (h3 _ _ hc).2.2 σ h.1
  rw [funext ((L2_holds g).1 γ.1)]
  exact ⟨_, _, hn h, he⟩

theorem isWeaklySpecial_translate (h : Nor 𝔩 σ) (γ : Sp g) : IsWeaklySpecial (act γ.1 '' ws 𝔩 σ) :=
  let ⟨𝔩', σ', h, e, _⟩ := exists_translate h γ
  ⟨𝔩', σ', h, e⟩

theorem IsWeaklySpecial.subset (hD : IsWeaklySpecial D) : D ⊆ siegel g := by
  obtain ⟨_, _, -, rfl⟩ := hD
  exact fun _ h => h.1

theorem IsWeaklySpecial.exists_eq (hD : IsWeaklySpecial D) (h : σ ∈ D) : ∃ 𝔩, Nor 𝔩 σ ∧ D = ws 𝔩 σ := by
  obtain ⟨𝔩, τ, hn, rfl⟩ := hD
  obtain ⟨h1, h2, -⟩ := (L9_holds g 𝔩 τ hn).2.1 σ h
  exact ⟨𝔩, h1, h2.symm⟩

theorem IsWeaklySpecial.eventually_eq (hD : IsWeaklySpecial D) (hσ : σ ∈ siegel g) {F G : Pt g → Pt g}
    (hF : AnalyticAt ℂ F σ) (hG : AnalyticAt ℂ G σ) (h : ∃ᶠ τ in 𝓝 σ, τ ∈ D ∧ F =ᶠ[𝓝[D] τ] G) :
    σ ∈ D ∧ F =ᶠ[𝓝[D] σ] G := by
  have hm : σ ∈ D := by
    obtain ⟨𝔩, τ, hn, rfl⟩ := hD
    exact (L9_holds g 𝔩 τ hn).2.2.1 σ hσ (h.mono fun _ e => e.1).mem_closure
  obtain ⟨𝔩, hn, rfl⟩ := hD.exists_eq hm
  have h : ∃ᶠ τ in 𝓝[ws 𝔩 σ] σ, F =ᶠ[𝓝[ws 𝔩 σ] τ] G := frequently_nhdsWithin_iff.2 (h.mono fun _ e => e.symm)
  rw [← map_siegelChartInverse_nhds_zero hn] at h ⊢
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((analyticAt_siegelChartInverse_slice (𝔩 := 𝔩) hσ hF).eventually_analyticAt.and
      ((analyticAt_siegelChartInverse_slice (𝔩 := 𝔩) hσ hG).eventually_analyticAt.and
        ((isOpen_boundedDomain hn).eventually_mem (x := 0) (siegelChartInverse_zero hσ).1)))
  obtain ⟨s, hs, hsb⟩ := ((frequently_map.1 h).and_eventually (ball_mem_nhds (0 : slice 𝔩 σ) hε)).exists
  rw [← map_siegelChartInverse_nhds hn (hb s hsb).2.2] at hs
  have := continuousSMul_slice 𝔩 σ
  exact ⟨hm, (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun t ht => (hb t ht).1)
    (fun t ht => (hb t ht).2.1) (convex_ball (0 : slice 𝔩 σ) ε).isPreconnected hsb hs).eventuallyEq_of_mem
      (ball_mem_nhds _ hε)⟩

theorem map_act_nhdsWithin_ge (hD : D ⊆ siegel g) (hσ : σ ∈ siegel g) (γ : Sp g) :
    𝓝[act γ.1 '' D] act γ.1 σ ≤ map (act γ.1) (𝓝[D] σ) := by
  have ht := (analyticAt_act γ⁻¹ (act_mem γ hσ)).continuousAt.continuousWithinAt.tendsto_nhdsWithin
    (s := act γ.1 '' D) (t := D) (by rintro _ ⟨τ, hτ, rfl⟩; rwa [act_inv_act γ (hD hτ)])
  rw [act_inv_act γ hσ] at ht
  refine le_map_of_right_inverse (eventually_nhdsWithin_of_forall ?_) ht
  rintro _ ⟨τ, hτ, rfl⟩
  exact congrArg (act γ.1) (act_inv_act γ (hD hτ))

variable {X : Type} [TopologicalSpace X] {P : PeriodMap X g} {U : Set X} {x : X} {τ : X → Pt g}
  {r : Pt g → X}

def IsChart (P : PeriodMap X g) (x : X) (τ : X → Pt g) (r : Pt g → X) : Prop :=
  ∀ᶠ y in 𝓝 x, τ y ∈ P.periods y ∧
    ContinuousAt τ y ∧ r (τ y) = y ∧ ContinuousAt r (τ y) ∧ AnalyticAt ℂ (τ ∘ r) (τ y)

theorem exists_isChart (h : P.IsBranch x τ) : ∃ r, IsChart P x τ r := h.2.imp fun _ => h.1.and

theorem IsChart.isBranch (h : IsChart P x τ r) : P.IsBranch x τ :=
  ⟨Eventually.mono h fun _ e => e.1, r, Eventually.mono h fun _ e => e.2⟩

theorem IsChart.eventually (h : IsChart P x τ r) : ∀ᶠ y in 𝓝 x, IsChart P y τ r :=
  Eventually.eventually_nhds h

theorem IsChart.left_inv (h : IsChart P x τ r) : r (τ x) = x := (Eventually.self_of_nhds h).2.2.1

theorem IsChart.tendsto (h : IsChart P x τ r) : Tendsto r (𝓝[D] τ x) (𝓝 x) := by
  simpa only [h.left_inv] using (Eventually.self_of_nhds h).2.2.2.1.tendsto.mono_left nhdsWithin_le_nhds

structure LiftsAt (P : PeriodMap X g) (D : Set (Pt g)) (x : X) (σ : Pt g) : Prop where
  mem : σ ∈ D
  mem_periods : σ ∈ P.periods x
  eventually : ∀ V ∈ 𝓝 x, ∀ᶠ σ' in 𝓝[D] σ, ∃ y ∈ V, σ' ∈ P.periods y

theorem IsChart.liftsAt_iff (h : IsChart P x τ r) :
    LiftsAt P D x (τ x) ↔ τ x ∈ D ∧ ∀ᶠ σ in 𝓝[D] τ x, τ (r σ) = σ := by
  refine ⟨fun hl => ⟨hl.mem, ?_⟩, fun ⟨hm, he⟩ => ⟨hm, h.isBranch.mem, fun V hV => ?_⟩⟩
  · obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 h.isBranch.eventually_eq
    filter_upwards [hl.eventually _ (inter_mem hV h.eventually), nhdsWithin_le_nhds hW]
      with σ ⟨y, ⟨hy, hc⟩, hp⟩ hσ
    obtain rfl : σ = τ y := hVW (mk_mem_prod hy hσ) hp
    rw [IsChart.left_inv hc]
  · filter_upwards [he, h.tendsto hV, h.tendsto.eventually h.isBranch.1] with σ e hσ hp
    exact ⟨r σ, hσ, by rwa [e] at hp⟩

theorem IsChart.eventually_liftsAt (h : IsChart P x τ r) (hl : LiftsAt P D x (τ x)) :
    ∀ᶠ σ in 𝓝[D] τ x, LiftsAt P D (r σ) σ := by
  have he := (h.liftsAt_iff.1 hl).2
  filter_upwards [he, eventually_eventually_nhdsWithin.2 he, h.tendsto.eventually h.eventually,
    self_mem_nhdsWithin] with σ e he hc hσ
  have := hc.liftsAt_iff (D := D)
  rw [e] at this
  exact this.2 ⟨hσ, he⟩

theorem LiftsAt.act (h : LiftsAt P D x σ) (hD : D ⊆ siegel g) {γ : Sp g} (hγ : γ ∈ P.Γ) :
    LiftsAt P (act γ.1 '' D) x (act γ.1 σ) :=
  ⟨mem_image_of_mem _ h.mem, (P.mem_periods_iff h.mem_periods).2 ⟨γ, hγ, rfl⟩, fun V hV =>
    Eventually.filter_mono (map_act_nhdsWithin_ge hD (hD h.mem) γ) <| eventually_map.2 <|
      (h.eventually V hV).mono fun _ ⟨y, hy, hp⟩ => ⟨y, hy, (P.mem_periods_iff hp).2 ⟨γ, hγ, rfl⟩⟩⟩

structure LinesStayInBoundary (P : PeriodMap X g) (U : Set X) : Prop where
  equations : ∀ x, ∃ S : Set (X → ℂ), S.Finite ∧ (∀ f ∈ S, P.HolomorphicAt f x) ∧
    ∀ᶠ y in 𝓝 x, y ∈ U ↔ ∃ f ∈ S, f y ≠ 0
  line : ∀ φ, P.IsLine φ → φ 0 ∉ U → ∀ᶠ s in 𝓝 0, φ s ∉ U

theorem LinesStayInBoundary.exists_equations (hU : LinesStayInBoundary P U) (h : P.IsBranch x τ) :
    ∃ (ι : Type) (_ : Finite ι) (F : ι → Pt g → ℂ), (∀ i, AnalyticAt ℂ (F i) (τ x)) ∧
      ∀ᶠ y in 𝓝 x, y ∈ U ↔ ∃ i, F i (τ y) ≠ 0 := by
  obtain ⟨S, hS, hf, hfU⟩ := hU.equations x
  choose F hF e using fun f : S => (hf f f.2).exists_eq h
  have := hS.to_subtype
  refine ⟨S, this, F, hF, ?_⟩
  filter_upwards [hfU, eventually_all.2 e] with y hy (e : ∀ f : S, f.1 y = F f (τ y))
  simp [hy, ← e]

theorem LinesStayInBoundary.isOpen (hU : LinesStayInBoundary P U) : IsOpen U := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨τ, h : P.IsBranch x τ⟩ := P.immersion x
  obtain ⟨ι, -, F, hF, e⟩ := hU.exists_equations h
  obtain ⟨i, hi⟩ := e.self_of_nhds.1 hx
  filter_upwards [e, ((hF i).continuousAt.comp h.continuousAt).eventually_ne hi]
    with y e hy using e.2 ⟨i, hy⟩

theorem LinesStayInBoundary.eventually_notMem (hU : LinesStayInBoundary P U) (hD : IsWeaklySpecial D) (h : IsChart P x τ r)
    (hl : LiftsAt P D x (τ x)) (hx : x ∉ U) : ∀ᶠ y in 𝓝 x, τ y ∈ D → y ∉ U := by
  obtain ⟨ι, _, F, hF, e⟩ := hU.exists_equations h.isBranch
  suffices hz : ∀ᶠ σ in 𝓝[D] τ x, ∀ i, F i σ = 0 by
    filter_upwards [e, h.isBranch.continuousAt.eventually (eventually_nhdsWithin_iff.1 hz)]
      with y e hz hy
    simpa [e] using hz hy
  obtain ⟨𝔩, hn, rfl⟩ := hD.exists_eq hl.mem
  refine eventually_all.2 fun i => eventually_eq_zero_of_lines hn (hF i) fun B hB => ?_
  have ht := tendsto_line hn hB
  have h0 : r (siegelChartInverse (τ x) ((0 : ℂ) • B)) = x := by rw [zero_smul, (siegelChartInverse_zero hn.1).2, h.left_inv]
  have hline : P.IsLine fun s => r (siegelChartInverse (τ x) (s • B)) :=
    ⟨by rw [ContinuousAt, h0]; exact h.tendsto.comp ht, _, hn.1, B, ((Disc.mem_slice hn).1 hB).1,
      (ht.eventually (h.eventually_liftsAt hl)).mono fun _ e => e.mem_periods⟩
  filter_upwards [hU.line _ hline (by rwa [h0]), ht.eventually (h.tendsto.eventually e),
    ht.eventually (h.liftsAt_iff.1 hl).2] with s hs e e'
  rw [e, e'] at hs
  exact by_contra fun hi => hs ⟨i, hi⟩

theorem LinesStayInBoundary.liftsAt_of_frequently (hU : LinesStayInBoundary P U) (hD : IsWeaklySpecial D)
    (h : P.IsBranch x τ) (hf : ∃ᶠ y in 𝓝 x, y ∈ U ∧ LiftsAt P D y (τ y)) :
    x ∈ U ∧ LiftsAt P D x (τ x) := by
  obtain ⟨r, hr⟩ := exists_isChart h
  have hl : LiftsAt P D x (τ x) := hr.liftsAt_iff.2 <|
    hD.eventually_eq (P.mem_siegel h.mem) (Eventually.self_of_nhds hr).2.2.2.2 analyticAt_id <|
      h.continuousAt.tendsto.frequently <| hf.mp <| hr.eventually.mono fun _ hy e => hy.liftsAt_iff.1 e.2
  refine ⟨by_contra fun hx => ?_, hl⟩
  obtain ⟨y, hy, hn⟩ := (hf.and_eventually (hU.eventually_notMem hD hr hl hx)).exists
  exact hn hy.2.mem hy.1

theorem LinesStayInBoundary.isClosed (hU : LinesStayInBoundary P U) (hn : Nor 𝔩 σ) :
    IsClosed {x ∈ U | ∃ (γ : Sp g) (σ' : Pt g), LiftsAt P (act γ.1 '' ws 𝔩 σ) x σ'} := by
  refine isClosed_iff_frequently.2 fun x hx => ?_
  obtain ⟨τ, h : P.IsBranch x τ⟩ := P.immersion x
  obtain ⟨O, K, hO, hxO, hK, hKs, hOK⟩ := (siegel_translations_and_compact_sets g).2.2.2.2 _ (P.mem_siegel h.mem)
  have : ∃ᶠ y in 𝓝 x, ∃ D ∈ meets (ws 𝔩 σ) K, y ∈ U ∧ LiftsAt P D y (τ y) := by
    refine hx.mp ?_
    filter_upwards [h.1, h.continuousAt.eventually (hO.eventually_mem hxO)] with y hp hyO ⟨hy, γ, σ', hl⟩
    obtain ⟨δ, hδ, e⟩ := (P.mem_periods_iff hl.mem_periods).1 hp
    have hl := hl.act (isWeaklySpecial_translate hn γ).subset hδ
    rw [← e, image_image] at hl
    exact ⟨_, ⟨⟨δ * γ, image_congr fun _ hz => (act_mul δ γ hz.1).symm⟩, _, hl.mem,
      hOK ⟨hyO, P.mem_siegel hp⟩⟩, hy, hl⟩
  obtain ⟨_, ⟨⟨γ, rfl⟩, -⟩, hf⟩ := ((translatesLocallyFinite_holds g 𝔩 σ hn).1 K hKs hK).frequently_exists.1 this
  exact (hU.liftsAt_of_frequently (isWeaklySpecial_translate hn γ) h hf).imp_right fun e => ⟨γ, _, e⟩

variable [CompactSpace X] [T2Space X]

theorem exists_liftsAt (hn : Nor 𝔩 σ) (h : ∀ᶠ σ' in 𝓝[ws 𝔩 σ] σ, ∃ x ∈ U, σ' ∈ orb ⊤ (P.periods x)) :
    ∃ x ∈ U, ∃ (γ : Sp g) (σ' : Pt g), LiftsAt P (act γ.1 '' ws 𝔩 σ) x σ' := by
  have hcharts : ∀ x : X, ∃ τ r, ∃ V ∈ 𝓝 x, V ⊆ {y | IsChart P y τ r} ∧ IsCompact V := fun x =>
    (P.immersion x).imp fun _ hτ => (exists_isChart hτ).imp fun _ hr => local_compact_nhds hr.eventually
  choose τ r V hV hc hK using hcharts
  obtain ⟨t, ht⟩ := finite_cover_nhds hV
  have : BaireSpace (slice 𝔩 σ) :=
    (Module.finBasis ℂ (slice 𝔩 σ)).equivFunL.toHomeomorph.symm.baireSpace
  have := (isOpen_boundedDomain hn).baireSpace
  have := (harishChandra hn).baireSpace
  have : Countable (Mat g ℤ) := inferInstanceAs (Countable (SymplecticIndex g → SymplecticIndex g → ℤ))
  let A : t × Sp g → Set (ws 𝔩 σ) := fun i => {z | act i.2.1 z.1 ∈ τ i.1 '' (V i.1 ∩ U)}
  have hA : ⋃ i, A i ∈ 𝓝 ⟨σ, (L9_holds g 𝔩 σ hn).1⟩ := by
    filter_upwards [(eventually_nhds_subtype_iff _ ⟨σ, (L9_holds g 𝔩 σ hn).1⟩ _).2 h]
      with z ⟨x, hx, γ, _, σ', hp, e⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (ht ▸ mem_univ x)
    obtain ⟨δ, -, e'⟩ := (P.mem_periods_iff hp).1 (IsChart.isBranch (hc i hxi)).mem
    refine mem_iUnion.2 ⟨(⟨i, hi⟩, δ * γ⁻¹), x, ⟨hxi, hx⟩, ?_⟩
    rw [act_mul _ _ z.2.1, e, act_inv_act _ (P.mem_siegel hp), e']
  obtain ⟨⟨i, γ⟩, z, ⟨x, ⟨hxi, hx⟩, e⟩, hz⟩ := exists_closure_mem_nhds hA
  have hcl : closure (A (i, γ)) ⊆ (fun z : ws 𝔩 σ => act γ.1 z.1) ⁻¹' (τ i '' V i) :=
    closure_minimal (fun _ hz => image_mono inter_subset_left hz) <|
      ((hK i).image_of_continuousOn fun _ hy =>
        (IsChart.isBranch (hc i hy)).continuousAt.continuousWithinAt).isClosed.preimage <|
      continuous_iff_continuousAt.2 fun z =>
        (analyticAt_act γ z.2.1).continuousAt.comp continuousAt_subtype_val
  refine ⟨x, hx, γ, _, (IsChart.liftsAt_iff (hc i hxi)).2 ⟨⟨z, z.2, e.symm⟩, ?_⟩⟩
  rw [e]
  refine Eventually.filter_mono (map_act_nhdsWithin_ge (fun _ hz => hz.1) z.2.1 γ) <|
    eventually_map.2 <| (eventually_nhds_subtype_iff _ z _).1 ?_
  filter_upwards [hz] with w hw
  obtain ⟨y, hy, e : _ = act γ.1 w.1⟩ := hcl hw
  rw [← e, IsChart.left_inv (hc i hy)]

theorem LinesStayInBoundary.exists_lift (hU : LinesStayInBoundary P U) (hD : IsWeaklySpecial D) (hx : x ∈ U)
    (hl : LiftsAt P D x σ) : ∃ φ : D → X, Continuous φ ∧ ∀ z, φ z ∈ U ∧ LiftsAt P D (φ z) z := by
  obtain ⟨_, _⟩ : ContractibleSpace D ∧ LocallyPathConnectedSpace D := by
    obtain ⟨𝔩, σ, hn, rfl⟩ := hD
    have := continuousSMul_slice 𝔩 σ
    have := (convex_boundedDomain hn).contractibleSpace ⟨0, (siegelChartInverse_zero hn.1).1⟩
    have : LocallyPathConnectedSpace (slice 𝔩 σ) :=
      (Module.finBasis ℂ (slice 𝔩 σ)).equivFunL.toHomeomorph.symm.locallyPathConnectedSpace
    have := (isOpen_boundedDomain hn).locallyPathConnectedSpace
    exact ⟨(harishChandra hn).symm.contractibleSpace, (harishChandra hn).locallyPathConnectedSpace⟩
  have hc : Continuous fun q : X × D => (q.1, q.2.1) := by fun_prop
  refine exists_section (R := {q : X × D | q.1 ∈ U ∧ LiftsAt P D q.1 q.2}) (isClosed_iff_frequently.2 ?_)
    ⟨(x, ⟨σ, hl.mem⟩), hx, hl⟩ ?_
  · rintro ⟨x, σ, hσ⟩ hf
    have hf : ∃ᶠ q in 𝓝 (x, σ), q.1 ∈ U ∧ LiftsAt P D q.1 q.2 := (hc.tendsto (x, ⟨σ, hσ⟩)).frequently hf
    obtain ⟨τ, h, rfl⟩ := P.exists_branch
      (P.mem_periods_of_frequently (hD.subset hσ) (hf.mono fun _ e => e.2.mem_periods))
    exact hU.liftsAt_of_frequently hD h <| (continuous_fst.tendsto (x, τ x)).frequently <|
      hf.mp <| h.eventually_eq.mono fun q e hq => e hq.2.mem_periods ▸ hq
  · rintro ⟨x, σ, hσ⟩ ⟨hx, hl : LiftsAt P D x σ⟩
    obtain ⟨τ, h, rfl⟩ := P.exists_branch hl.mem_periods
    obtain ⟨r, hr⟩ := exists_isChart h
    have ht : Tendsto Subtype.val (𝓝 (⟨τ x, hσ⟩ : D)) (𝓝[D] τ x) := (map_nhds_subtype_val _).le
    refine ⟨r ∘ Subtype.val, hr.tendsto.comp ht, ht.eventually
      ((hr.tendsto.eventually (hU.isOpen.eventually_mem hx)).and (hr.eventually_liftsAt hl)), ?_⟩
    filter_upwards [(hc.tendsto (x, ⟨τ x, hσ⟩)).eventually h.eventually_eq,
      (continuous_fst.tendsto (x, (⟨τ x, hσ⟩ : D))).eventually hr.eventually] with q e hq hm
    exact ((congrArg r (e hm.2.mem_periods)).trans hq.left_inv).symm

end Lift

open Lift in
theorem compactLift : CompactLift := by
  intro X _ _ _ g P U hf hline 𝔩 τ hn h
  have hU : LinesStayInBoundary P U := ⟨hf, hline⟩
  obtain ⟨x, hx, γ, σ, hl⟩ := exists_liftsAt hn h
  obtain ⟨𝔩', τ', hn', e, hd⟩ := exists_translate hn γ
  obtain ⟨φ, hφ, hm⟩ := hU.exists_lift (isWeaklySpecial_translate hn γ) hx hl
  obtain ⟨φ, rfl⟩ : ∃ ψ : Pt g → X, ψ ∘ Subtype.val = φ :=
    ⟨_, Function.extend_comp Subtype.val_injective φ fun _ => x⟩
  refine ⟨𝔩', τ', _, φ, hn', hd, (hU.isClosed hn).isCompact, fun _ hy => hy.1, ?_⟩
  rw [← e]
  exact ⟨continuousOn_iff_continuous_domRestrict.2 hφ, fun z hz =>
    ⟨⟨(hm ⟨z, hz⟩).1, γ, z, (hm ⟨z, hz⟩).2⟩, (hm ⟨z, hz⟩).2.mem_periods⟩⟩

end MainClauses.AnabelianReciprocity.Forms.Hecke

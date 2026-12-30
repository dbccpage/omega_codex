import Gln.ForMathlib.Complex.Uniformization.Univalent
import Gln.ForMathlib.Topology.ProperCovering
later_mathlib

open Complex Filter Set Topology
open scoped Manifold

variable {S E T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace E]
    [ChartedSpace ℂ E]
  [TopologicalSpace T] [ChartedSpace ℂ T] [IsManifold 𝓘(ℂ) 1 S] {s : S} {f : S → T} {V : Set S}

theorem MDifferentiable.eq_of_forall_norm_le [PreconnectedSpace S] {f : S → ℂ} (hf : MDiff f)
    (le : ∀ x, ‖f x‖ ≤ ‖f s‖) (x : S) : f x = f s :=
  hf.mdifferentiableOn.eqOn_of_isPreconnected_of_isMaxOn_norm isPreconnected_univ
    isOpen_univ trivial
    (fun x _ ↦ le x) trivial

theorem MDifferentiable.noncompactSpace [PreconnectedSpace S] {f : S → ℂ} (hf : MDiff f)
    (ne : ∃ x y, f x ≠ f y) : NoncompactSpace S :=
  have ⟨x, y, ne⟩ := ne
  not_compactSpace_iff.1 fun _ ↦ ne (hf.apply_eq_of_compactSpace x y)

abbrev HolomorphicAt (f : S → ℂ) (s : S) : Prop := ∀ᶠ x in 𝓝 s, MDiffAt f x

theorem HolomorphicAt.exists_analyticAt {g : S → ℂ} (hg : HolomorphicAt g s) :
    ∃ G, AnalyticAt ℂ G (chartAt ℂ s s) ∧ g =ᶠ[𝓝 s] G ∘ chartAt ℂ s := by
  have mem := mem_chart_source ℂ s
  set e := chartAt ℂ s
  refine ⟨g ∘ e.symm, analyticAt_iff_eventually_differentiableAt.2 ?_,
    (e.eventually_left_inverse mem).mono fun _ eq ↦ congr(g $eq).symm⟩
  filter_upwards
    [e.open_target.mem_nhds (e.map_source mem), (e.tendsto_symm mem).eventually hg] with z hz hg
  exact (hg.comp z ((mdifferentiable_chart s).mdifferentiableAt_symm hz)).differentiableAt

variable [IsManifold 𝓘(ℂ) 1 T]

namespace MDifferentiable

variable (hf : MDiff f)
include hf

variable (s) in
theorem exists_analyticAt : ∃ G, AnalyticAt ℂ G (chartAt ℂ s s) ∧
    chartAt ℂ (f s) ∘ f =ᶠ[𝓝 s] G ∘ chartAt ℂ s ∧
      f =ᶠ[𝓝 s] (chartAt ℂ (f s)).symm ∘ G ∘ chartAt ℂ s := by
  have near : ∀ᶠ x in 𝓝 s, f x ∈ (chartAt ℂ (f s)).source :=
    hf.continuous.continuousAt (chart_source_mem_nhds ℂ _)
  obtain ⟨G, hG, eq⟩ := HolomorphicAt.exists_analyticAt (near.mono fun x hx ↦
    ((mdifferentiable_chart _).mdifferentiableAt hx).comp x (hf x))
  refine ⟨G, hG, eq, ?_⟩
  filter_upwards [near, eq] with x hx eq
  exact ((chartAt ℂ (f s)).left_inv hx).symm.trans (congrArg _ eq)

theorem exists_localInverse_of_injOn (hV : V ∈ 𝓝 s) (injective : InjOn f V) :
    map f (𝓝 s) = 𝓝 (f s) ∧ ∃ χ : T → S, MDiffAt χ (f s) ∧ ∀ᶠ x in 𝓝 s, χ (f x) = x := by
  obtain ⟨G, analytic, eq, f_eq⟩ := hf.exists_analyticAt s
  obtain ⟨mem, mem'⟩ := And.intro (mem_chart_source ℂ s) (mem_chart_source ℂ (f s))
  set e := chartAt ℂ s
  set e' := chartAt ℂ (f s)
  let N := V ∩ {x | f x = e'.symm (G (e x))}
  have once : InjOn G (e '' N) := by
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩ _ ⟨y, ⟨hy, hy'⟩, rfl⟩ same
    rw [injective hx hy (hx'.trans (same ▸ hy'.symm))]
  have ne : deriv G (e s) ≠ 0 :=
    analytic.deriv_ne_zero_of_injOn (e.image_mem_nhds mem (inter_mem hV f_eq)) once
  obtain ⟨ψ, hψ, inverse⟩ : ∃ ψ, AnalyticAt ℂ ψ (G (e s)) ∧ ∀ᶠ z in 𝓝 (e s), ψ (G z) = z :=
    ⟨_, analytic.analyticAt_localInverse ne, analytic.hasStrictDerivAt.eventually_left_inverse ne⟩
  have centre : e' (f s) = G (e s) := eq.self_of_nhds
  refine ⟨?isOpen, e.symm ∘ ψ ∘ e', ?holomorphic, ?inverse⟩
  case isOpen =>
    rw [← e'.symm_map_nhds_eq mem', centre, ← analytic.hasStrictDerivAt.map_nhds_eq ne,
      ← e.map_nhds_eq mem]
    exact map_congr f_eq
  case holomorphic =>
    exact ((mdifferentiable_chart s).mdifferentiableAt_symm (e.map_source mem)).comp_of_eq _
      (hψ.differentiableAt.mdifferentiableAt.comp_of_eq _
        ((mdifferentiable_chart _).mdifferentiableAt mem') centre)
      ((congrArg ψ centre).trans inverse.self_of_nhds)
  case inverse =>
    filter_upwards [eq, (e.continuousAt mem).eventually inverse, e.eventually_left_inverse mem]
      with x (eq : e' (f x) = G (e x)) back left
    simp [eq, back, left]

theorem of_comp_left {φ : E → S} {x : E} (hV : V ∈ 𝓝 (φ x)) (injective : InjOn f V)
    (hφ : ContinuousAt φ x)
    (comp : MDiffAt (f ∘ φ) x) : MDiffAt φ x :=
  have ⟨_, _, hχ, inverse⟩ := hf.exists_localInverse_of_injOn hV injective
  (hχ.comp x comp).congr_of_eventuallyEq (.symm (hφ inverse))

theorem of_comp_right (injective : IsLocallyInjective f) {G : T → E}
    (comp : MDiff (G ∘ f)) (s : S) :
    MDiffAt G (f s) := by
  obtain ⟨V, hV, injective⟩ := isLocallyInjective_iff_nhds.1 injective s
  obtain ⟨map_eq, χ, hχ, inverse⟩ := hf.exists_localInverse_of_injOn hV injective
  exact ((comp _).comp _ hχ).congr_of_eventuallyEq (map_eq.ge (inverse.mono (by simp +contextual)))

variable (injective : f.Injective)
include injective

theorem isOpenEmbedding : IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf.continuous injective <|
  .of_nhds_le fun _ ↦ (hf.exists_localInverse_of_injOn univ_mem injective.injOn).1.ge

theorem exists_comp_eq {g : E → T} (hg : MDiff g) (mem : ∀ x, g x ∈ range f) :
    ∃ φ : E → S, MDiff φ ∧ ∀ x, f (φ x) = g x := by
  obtain ⟨φ, rfl⟩ := range_subset_range_iff_exists_comp.1 (range_subset_iff.2 mem)
  have continuous : Continuous φ := (hf.isOpenEmbedding injective).continuous_iff.2 hg.continuous
  exact ⟨φ, fun x ↦ hf.of_comp_left univ_mem injective.injOn continuous.continuousAt (hg x),
    fun _ ↦ rfl⟩

end MDifferentiable

theorem MDifferentiable.differentiableOn_range {f : S → ℂ} (hf : MDiff f)
    (injective : IsLocallyInjective f)
    {G : ℂ → ℂ} (hG : MDiff (G ∘ f)) : DifferentiableOn ℂ G (range f) :=
  forall_mem_range.2 fun s ↦
    (hf.of_comp_right injective hG s).differentiableAt.differentiableWithinAt

theorem IsCoveringMapOn.exists_mdifferentiable_lift [SimplyConnectedSpace E] {Ω : Set T}
    (covering : IsCoveringMapOn f Ω) (hf : MDiff f) {g : E → T} (hg : MDiff g)
    (mem : ∀ w, g w ∈ Ω) {w : E} (eq : f s = g w) :
    ∃ φ : E → S, MDiff φ ∧ (∀ v, f (φ v) = g v) ∧ φ w = s := by
  have := ChartedSpace.locallyPathConnectedSpace ℂ E
  obtain ⟨φ, ⟨through, rfl : f ∘ φ = g⟩, -⟩ :=
    covering.existsUnique_continuousMap_lifts ⟨g, hg.continuous⟩ eq mem
  refine ⟨φ, fun v ↦ ?_, fun _ ↦ rfl, through⟩
  obtain ⟨e, inside, f_eq⟩ := covering.isLocalHomeomorphOn (φ v) (mem v)
  exact hf.of_comp_left (e.open_source.mem_nhds inside) (f_eq ▸ e.injOn) (φ.continuousAt v) (hg v)

section Atlas

variable {X : Type} [TopologicalSpace X]

theorem exists_isManifold_of_transitions (χ : X → OpenPartialHomeomorph X S)
    (mem : ∀ x, x ∈ (χ x).source) (transition : ∀ x y, ∀ t ∈ (χ x).target,
      (χ x).symm t ∈ (χ y).source → MDiffAt (χ y ∘ (χ x).symm) t) :
    ∃ _ : ChartedSpace ℂ X, IsManifold 𝓘(ℂ) 1 X ∧ (∀ x, MDiffAt (χ x) x) ∧
      ∀ x, chartAt ℂ x = chartAt ℂ (χ x x) ∘ χ x := by
  let ψ (x) := (χ x).trans (chartAt ℂ (χ x x))
  let _ : ChartedSpace ℂ X := ⟨range ψ, ψ, by simp [ψ, mem], mem_range_self⟩
  have manifold : IsManifold 𝓘(ℂ) 1 X := isManifold_of_contDiffOn _ _ _ <| by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    suffices DifferentiableOn ℂ (ψ y ∘ (ψ x).symm) ((ψ x).symm.trans (ψ y)).source by
      simpa using this.contDiffOn (OpenPartialHomeomorph.open_source _)
    rintro z ⟨⟨first, target⟩, source, last⟩
    have inner := (transition x y _ target source).comp z
      ((mdifferentiable_chart _).mdifferentiableAt_symm first)
    exact (((mdifferentiable_chart _).mdifferentiableAt last).comp z
      inner).differentiableAt.differentiableWithinAt
  exact ⟨_, manifold, fun x ↦ mdifferentiableAt_iff_target.2 ⟨(χ x).continuousAt (mem x),
    (mdifferentiable_chart x).mdifferentiableAt (mem_chart_source ℂ x)⟩, fun _ ↦ rfl⟩

theorem exists_isManifold_of_isOpenEmbedding {e : X → S → X}
    (he : ∀ x, IsOpenEmbedding (e x)) (centre : ∀ x, e x s = x) {c : X → X → ℂ}
    (hc : ∀ x y, MDiff (c x ∘ e y)) (injective : ∀ x, (c x ∘ e x).Injective) :
    ∃ _ : ChartedSpace ℂ X, IsManifold 𝓘(ℂ) 1 X ∧
      ∀ g : X → ℂ, (∀ x, MDiff (g ∘ e x)) → MDiff g := by
  have := Nonempty.intro s
  let χ (x) := ((he x).toOpenPartialHomeomorph _).symm
  have mem (x) : x ∈ (χ x).source := by simpa [χ] using ⟨s, centre x⟩
  have inverse {x y} (hy : y ∈ (χ x).source) (g : X → ℂ) :
      g =ᶠ[𝓝 y] (g ∘ e x) ∘ χ x :=
    ((χ x).eventually_left_inverse hy).mono fun _ eq ↦ congrArg g eq.symm
  have transition (x y t) (ht : e x t ∈ (χ y).source) : MDiffAt (χ y ∘ e x) t :=
    have continuous : ContinuousAt (e x) t := (he x).continuous.continuousAt
    (hc y y).of_comp_left univ_mem (injective y).injOn (((χ y).continuousAt ht).comp continuous)
      ((hc y x t).congr_of_eventuallyEq ((inverse ht (c y)).comp_tendsto continuous).symm)
  obtain ⟨_, manifold, holomorphic, -⟩ :=
    exists_isManifold_of_transitions χ mem fun x y t _ ↦ transition x y t
  exact ⟨_, manifold, fun g hg x ↦
    ((hg x _).comp x (holomorphic x)).congr_of_eventuallyEq (inverse (mem x) g)⟩

theorem IsLocalHomeomorph.exists_isManifold {π : X → S} (hπ : IsLocalHomeomorph π) :
    ∃ _ : ChartedSpace ℂ X, IsManifold 𝓘(ℂ) 1 X ∧ MDiff π ∧
      ∀ x, chartAt ℂ x = chartAt ℂ (π x) ∘ π := by
  choose χ mem (eq : ∀ x, π = χ x) using hπ
  have transition {x y t} (ht : t ∈ (χ x).target) : χ y ∘ (χ x).symm =ᶠ[𝓝 t] id := by
    simpa only [← eq] using! (χ x).eventually_right_inverse ht
  obtain ⟨_, manifold, holomorphic, chart⟩ := exists_isManifold_of_transitions χ mem
    fun _ _ _ ht _ ↦ mdifferentiableAt_id.congr_of_eventuallyEq (transition ht)
  simp only [← eq] at holomorphic chart
  exact ⟨_, manifold, holomorphic, chart⟩

end Atlas

section Local

variable {p : S} {f g : S → ℂ} {K : Set S}

omit [IsManifold 𝓘(ℂ) 1 S] in
theorem HolomorphicAt.continuousAt (hf : HolomorphicAt f s) : ContinuousAt f s :=
  hf.self_of_nhds.continuousAt

omit [IsManifold 𝓘(ℂ) 1 S] in
theorem AnalyticAt.holomorphicAt {G : ℂ → ℂ} (hG : AnalyticAt ℂ G (f s)) (hf : HolomorphicAt f s)
    (eq : g =ᶠ[𝓝 s] G ∘ f) : HolomorphicAt g s := by
  filter_upwards
    [hf, hf.continuousAt.eventually hG.eventually_analyticAt, eq.eventuallyEq_nhds] with x hf hG eq
  exact (hG.differentiableAt.mdifferentiableAt.comp x hf).congr_of_eventuallyEq eq

theorem holomorphicAt_chartAt (hs : s ∈ (chartAt ℂ p).source) : HolomorphicAt (chartAt ℂ p) s :=
  eventually_of_mem ((chartAt ℂ p).open_source.mem_nhds hs) fun _ ↦
    (mdifferentiable_chart p).mdifferentiableAt

theorem HolomorphicAt.eventually_eq (hf : HolomorphicAt f s) (max : IsLocalMax (norm ∘ f) s) :
    ∀ᶠ x in 𝓝 s, f x = f s := by
  have shifted : HolomorphicAt (f · + f s) s := hf.mono fun _ hx ↦ hx.add mdifferentiableAt_const
  filter_upwards [norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax hf max,
    norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax shifted max.norm_add_self] with x same sum
  exact eq_of_norm_eq_of_norm_add_eq same (by simp [sum, SameRay.rfl.norm_add, same])

theorem norm_le_of_frontier [T2Space S] [PreconnectedSpace S] [NoncompactSpace S] (hK : IsCompact K)
    (hf : ∀ x ∈ K, HolomorphicAt f x) {C : ℝ}
    (le : ∀ x ∈ frontier K, ‖f x‖ ≤ C) : ∀ x ∈ K, ‖f x‖ ≤ C := by
  intro x hx
  have continuous : ContinuousOn (norm ∘ f) K :=
    fun x hx ↦ (hf x hx).continuousAt.norm.continuousWithinAt
  obtain ⟨a, ha, max : IsMaxOn (norm ∘ f) K a⟩ := hK.exists_isMaxOn ⟨x, hx⟩ continuous
  let M := K ∩ (norm ∘ f) ⁻¹' {‖f a‖}
  have closed : IsClosed M :=
    continuous.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  obtain ⟨y, hy⟩ : (frontier M).Nonempty :=
    nonempty_frontier_iff.2 ⟨⟨a, ha, rfl⟩, mt (eq_univ_of_subset inter_subset_left) hK.ne_univ⟩
  obtain ⟨mem, eq : ‖f y‖ = ‖f a‖⟩ := closed.frontier_subset hy
  have rim : y ∉ interior K := fun inside ↦ hy.2 <| by
    rw [mem_interior_iff_mem_nhds] at inside ⊢
    have local_max : IsLocalMax (norm ∘ f) y :=
      eventually_of_mem inside fun z hz ↦ (max hz).trans eq.ge
    filter_upwards
      [inside, norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax (hf y mem) local_max]
      with z hz same using ⟨hz, same.trans eq⟩
  exact (max hx).trans (eq.ge.trans (le y ⟨subset_closure mem, rim⟩))

theorem MDifferentiable.nhds_le_map [PreconnectedSpace S] [T1Space T] {f : S → T} (hf : MDiff f)
    (ne : ∃ x y, f x ≠ f y) (s : S) : 𝓝 (f s) ≤ map f (𝓝 s) ∧ ∀ᶠ x in 𝓝[≠] s, f x ≠ f s := by
  have alternative (s) (varies : ¬∀ᶠ x in 𝓝 s, f x = f s) :
      𝓝 (f s) ≤ map f (𝓝 s) ∧ ∀ᶠ x in 𝓝[≠] s, f x ≠ f s := by
    obtain ⟨mem, mem'⟩ := And.intro (mem_chart_source ℂ s) (mem_chart_source ℂ (f s))
    obtain ⟨G, hG, eq, f_eq⟩ := hf.exists_analyticAt s
    set e := chartAt ℂ s
    set e' := chartAt ℂ (f s)
    have centre : e' (f s) = G (e s) := eq.self_of_nhds
    replace varies : ¬∀ᶠ u in 𝓝 (e s), G u = G (e s) := fun constant ↦ varies <| by
      filter_upwards [f_eq, e.continuousAt mem constant] with x eq (same : G (e x) = G (e s))
      simp [eq, same, ← centre, mem']
    constructor
    · grw [map_congr f_eq, ← map_map, ← map_map, e.map_nhds_eq mem, ← e'.symm_map_nhds_eq mem',
        centre, hG.eventually_constant_or_nhds_le_map_nhds.resolve_left varies]
    · have isolated := (hG.eventually_eq_or_eventually_ne analyticAt_const).resolve_left varies
      filter_upwards [nhdsWithin_le_nhds eq, e.eventually_ne_nhdsWithin mem, nhdsWithin_le_nhds
        (e.continuousAt mem (eventually_nhdsWithin_iff.1 isolated))] with x eq ne off same
      exact off ne (eq.symm.trans (congr(e' $same).trans centre))
  refine alternative s fun constant ↦ ?_
  let M := interior (f ⁻¹' {f s})
  have closed : IsClosed M := isClosed_of_closure_subset fun z hz ↦ by_contra fun off ↦ by
    have value : f z = f s :=
      (isClosed_singleton.preimage hf.continuous).closure_interior_subset hz
    have isolated := (alternative z (value ▸ mem_interior_iff_mem_nhds.not.1 off)).2
    obtain ⟨x, differs, hx⟩ := mem_closure_iff_nhds.1 hz _ (eventually_nhdsWithin_iff.1 isolated)
    exact differs (ne_of_mem_of_not_mem hx off) (value ▸ (interior_subset (s := {x | f x = f s}) hx : f x = f s))
  have all : M = univ :=
    IsClopen.eq_univ ⟨closed, isOpen_interior⟩ ⟨s, mem_interior_iff_mem_nhds.2 constant⟩
  have same (x) : f x = f s := interior_subset (s := {x | f x = f s}) (all.ge (mem_univ x))
  simp [same] at ne

theorem MDifferentiable.eventually_ne [PreconnectedSpace S] [T1Space T] {f : S → T} (hf : MDiff f)
    (ne : ∃ x y, f x ≠ f y) (c : T) (s : S) : ∀ᶠ x in 𝓝[≠] s, f x ≠ c := by
  obtain rfl | off := eq_or_ne (f s) c
  · exact (hf.nhds_le_map ne s).2
  · exact nhdsWithin_le_nhds ((hf s).continuousAt.eventually_ne off)

end Local

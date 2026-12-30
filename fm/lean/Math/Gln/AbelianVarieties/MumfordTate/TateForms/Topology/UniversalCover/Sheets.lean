import Gln.AbelianVarieties.MumfordTate.TateForms.Topology.UniversalCover.Defs

open Matrix Topology Filter Metric PowerSeries
open scoped Pointwise ContDiff

noncomputable section
namespace MumfordTateTateForms.V

variable {Z : Type} [TopologicalSpace Z] {x : Z}

open Path.Homotopic.Quotient in
theorem homotopicQuotient_trans_left_cancel {a b c : Z} (γ : Path.Homotopic.Quotient a b) {p q : Path.Homotopic.Quotient b c}
    (h : γ.trans p = γ.trans q) : p = q := by
  have := congrArg (γ.symm.trans ·) h
  simpa only [← trans_assoc, symm_trans, refl_trans] using this

theorem self_mem_sheet {U : Set Z} {y : UniversalCover₂ x} (h : y.1 ∈ U) : y ∈ sheet U y :=
  ⟨Path.refl _, fun _ => h, (Path.Homotopic.Quotient.trans_refl _).symm⟩
theorem fst_mem_of_mem_sheet {U : Set Z} {y y' : UniversalCover₂ x} (h : y' ∈ sheet U y) : y'.1 ∈ U := by
  obtain ⟨δ, h, -⟩ := h
  simpa using h 1
theorem sheet_mono {U V : Set Z} (h : U ⊆ V) (y : UniversalCover₂ x) : sheet U y ⊆ sheet V y :=
  fun _ ⟨δ, a, b⟩ => ⟨δ, fun t => h (a t), b⟩
theorem sheet_subset_of_mem_sheet {U : Set Z} {y y' : UniversalCover₂ x} (h : y' ∈ sheet U y) : sheet U y' ⊆ sheet U y := by
  rintro y'' ⟨δ', a', b'⟩
  obtain ⟨δ, a, b⟩ := h
  refine ⟨δ.trans δ', fun t => ?_, ?_⟩
  · have : (δ.trans δ') t ∈ Set.range δ ∪ Set.range δ' := Path.trans_range δ δ' ▸ ⟨t, rfl⟩
    rcases this with ⟨s, e⟩ | ⟨s, e⟩
    · exact e ▸ a s
    · exact e ▸ a' s
  · rw [b', b, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
theorem mem_sheet_symm {U : Set Z} {y y' : UniversalCover₂ x} (h : y' ∈ sheet U y) : y ∈ sheet U y' := by
  obtain ⟨δ, a, b⟩ := h
  refine ⟨δ.symm, fun t => a _, ?_⟩
  rw [b, Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
theorem sheet_open {U : Set Z} (h : IsOpen U) (y : UniversalCover₂ x) : IsOpen (sheet U y) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, y, h, rfl⟩

theorem universalCover_mem_nhds_iff (y : UniversalCover₂ x) (s : Set (UniversalCover₂ x)) : s ∈ 𝓝 y ↔ ∃ U ∈ 𝓝 y.1, sheet U y ⊆ s := by
  constructor
  · intro h
    obtain ⟨t, ts, ht, yt⟩ := _root_.mem_nhds_iff.1 h
    suffices ∃ U ∈ 𝓝 y.1, sheet U y ⊆ t from this.imp fun U k => ⟨k.1, k.2.trans ts⟩
    clear ts h
    have ht' : TopologicalSpace.GenerateOpen {s | ∃ U y, IsOpen U ∧ s = sheet U y} t := ht
    clear ht
    induction ht' with
    | basic t k =>
      obtain ⟨U, y', hU, rfl⟩ := k
      exact ⟨U, hU.mem_nhds (fst_mem_of_mem_sheet yt), sheet_subset_of_mem_sheet yt⟩
    | univ => exact ⟨Set.univ, univ_mem, Set.subset_univ _⟩
    | inter a b _ _ ha hb =>
      obtain ⟨U, hU, k⟩ := ha yt.1
      obtain ⟨V, hV, k'⟩ := hb yt.2
      exact ⟨U ∩ V, inter_mem hU hV, Set.subset_inter ((sheet_mono Set.inter_subset_left y).trans k)
        ((sheet_mono Set.inter_subset_right y).trans k')⟩
    | sUnion T _ ih =>
      obtain ⟨a, ha, ya⟩ := yt
      obtain ⟨U, hU, k⟩ := ih a ha ya
      exact ⟨U, hU, k.trans (Set.subset_sUnion_of_mem ha)⟩
  · rintro ⟨U, hU, k⟩
    obtain ⟨V, VU, hV, yV⟩ := _root_.mem_nhds_iff.1 hU
    exact mem_of_superset ((sheet_open hV y).mem_nhds (self_mem_sheet yV)) ((sheet_mono VU y).trans k)

theorem universalCover_continuous_fst : Continuous fun y : UniversalCover₂ x => y.1 :=
  continuous_iff_continuousAt.2 fun y U hU => (universalCover_mem_nhds_iff y _).2 ⟨U, hU, fun _ h => fst_mem_of_mem_sheet h⟩

theorem smul_sheet (g : FundamentalGroup Z x) (U : Set Z) (y y' : UniversalCover₂ x) :
    g • y' ∈ sheet U (g • y) ↔ y' ∈ sheet U y := by
  constructor
  · rintro ⟨δ, a, b⟩
    exact ⟨δ, a, homotopicQuotient_trans_left_cancel (FundamentalGroup.toPath g⁻¹)
      (Eq.trans b (Path.Homotopic.Quotient.trans_assoc _ _ _))⟩
  · rintro ⟨δ, a, b⟩
    refine ⟨δ, a, Eq.trans ?_ (Path.Homotopic.Quotient.trans_assoc _ _ _).symm⟩
    exact congrArg (Path.Homotopic.Quotient.trans (FundamentalGroup.toPath g⁻¹)) b

theorem universalCover_continuousConstSMul : ContinuousConstSMul (FundamentalGroup Z x) (UniversalCover₂ x) :=
  ⟨fun g => continuous_iff_continuousAt.2 fun y s hs => by
    obtain ⟨U, hU, k⟩ := (universalCover_mem_nhds_iff _ _).1 hs
    exact (universalCover_mem_nhds_iff y _).2 ⟨U, hU, fun y' h => k ((smul_sheet g U y y').2 h)⟩⟩

theorem universalCover_exists_smul_of_fst_eq {y y' : UniversalCover₂ x} (h : y.1 = y'.1) : ∃ g : FundamentalGroup Z x, y' = g • y := by
  obtain ⟨p, c⟩ := y
  obtain ⟨p', c'⟩ := y'
  obtain rfl : p = p' := h
  refine ⟨(FundamentalGroup.fromPath (c'.trans c.symm))⁻¹, Sigma.ext rfl (heq_of_eq ?_)⟩
  show c' = Path.Homotopic.Quotient.trans
    (FundamentalGroup.toPath (FundamentalGroup.fromPath (c'.trans c.symm))⁻¹⁻¹) c
  rw [inv_inv]
  show c' = (c'.trans c.symm).trans c
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

theorem injOn_fst_sheet {U : Set Z} (hU : Good U) (y : UniversalCover₂ x) : Set.InjOn (fun p : UniversalCover₂ x => p.1) (sheet U y) := by
  rintro ⟨p, c⟩ ⟨δ, a, b⟩ ⟨p', c'⟩ ⟨δ', a', b'⟩ h
  obtain rfl : p = p' := h
  refine Sigma.ext rfl (heq_of_eq (Eq.trans b (Eq.trans ?_ b'.symm)))
  exact congrArg _ (Path.Homotopic.Quotient.eq.2 (hU.2.2 _ _ δ δ' a a'))

theorem Good.disj {U : Set Z} (hU : Good U) (y : UniversalCover₂ x) (g : FundamentalGroup Z x) {p : UniversalCover₂ x}
    (h : p ∈ sheet U y) (k : g • p ∈ sheet U y) : g = 1 := by
  have e := injOn_fst_sheet hU y k h rfl
  obtain ⟨p, c⟩ := p
  have e' : Path.Homotopic.Quotient.trans (FundamentalGroup.toPath g⁻¹) c = c :=
    eq_of_heq (Sigma.ext_iff.1 e).2
  have := congrArg (·.trans c.symm) e'
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl] at this
  exact inv_eq_one.1 this

theorem exists_mem_sheet_of_joinedIn {U : Set Z} (y : UniversalCover₂ x) {q : Z} (h : JoinedIn U y.1 q) : ∃ p ∈ sheet U y, p.1 = q := by
  obtain ⟨δ, a⟩ := h
  exact ⟨⟨q, y.2.trans (Path.Homotopic.Quotient.mk δ)⟩, ⟨δ, a, rfl⟩, rfl⟩

theorem universalCover_isOpenMap_fst [LocallyPathConnectedSpace Z] : IsOpenMap fun p : UniversalCover₂ x => p.1 :=
  isOpenMap_iff_nhds_le.2 fun y s hs => by
    obtain ⟨U, hU, k⟩ := (universalCover_mem_nhds_iff _ _).1 hs
    refine mem_of_superset (pathComponentIn_mem_nhds hU) fun q hq => ?_
    obtain ⟨p, hp, rfl⟩ := exists_mem_sheet_of_joinedIn y hq
    exact k hp

theorem Good.homeo [LocallyPathConnectedSpace Z] {U : Set Z} (hU : Good U) (y : UniversalCover₂ x) (hy : y.1 ∈ U) :
    ∃ e : OpenPartialHomeomorph (UniversalCover₂ x) Z, e.source = sheet U y ∧ e.target = U ∧ ∀ p, e p = p.1 := by
  haveI : Nonempty (UniversalCover₂ x) := ⟨y⟩
  have bij : Set.BijOn (fun p : UniversalCover₂ x => p.1) (sheet U y) U :=
    ⟨fun _ h => fst_mem_of_mem_sheet h, injOn_fst_sheet hU y, fun q hq => exists_mem_sheet_of_joinedIn y (hU.2.1.joinedIn _ hy _ hq)⟩
  exact ⟨OpenPartialHomeomorph.ofContinuousOpen (bij.toPartialEquiv _ _ _) universalCover_continuous_fst.continuousOn
    universalCover_isOpenMap_fst (sheet_open hU.1 y), rfl, rfl, fun _ => rfl⟩

theorem good_of_ball (e : OpenPartialHomeomorph ℂ Z) {r : ℝ} (hr : 0 < r) (h : e.source = ball 0 r) :
    Good e.target := by
  have cv : Convex ℝ e.source := h ▸ convex_ball 0 r
  refine ⟨e.open_target, ?_, fun p q δ δ' a a' => ?_⟩
  · rw [← e.image_source_eq_target]
    exact (cv.isPathConnected (h ▸ ⟨0, mem_ball_self hr⟩)).image' e.continuousOn
  · have c : Continuous fun t => e.symm (δ t) := e.continuousOn_symm.comp_continuous δ.continuous a
    have c' : Continuous fun t => e.symm (δ' t) := e.continuousOn_symm.comp_continuous δ'.continuous a'
    have key : ∀ (s : ℝ) (z : ℂ), (1 - s) • z + s • z = z := fun s z => by rw [← add_smul]; simp
    refine ⟨⟨⟨⟨fun z => e ((1 - (z.1 : ℝ)) • e.symm (δ z.2) + (z.1 : ℝ) • e.symm (δ' z.2)), ?_⟩, ?_, ?_⟩, ?_⟩⟩
    · refine e.continuousOn.comp_continuous ?_ fun z => cv (e.map_target (a _)) (e.map_target (a' _))
        (sub_nonneg.2 z.1.2.2) z.1.2.1 (by ring)
      have s : Continuous fun z : unitInterval × unitInterval => (z.1 : ℝ) := by fun_prop
      exact ((continuous_const.sub s).smul (c.comp continuous_snd)).add (s.smul (c'.comp continuous_snd))
    · intro t
      simpa using e.right_inv (a t)
    · intro t
      simpa using e.right_inv (a' t)
    · intro s t ht
      have : δ' t = δ t := by
        rcases ht with rfl | rfl <;> simp
      show e ((1 - (s : ℝ)) • e.symm (δ t) + (s : ℝ) • e.symm (δ' t)) = δ t
      rw [this, key]
      exact e.right_inv (a t)

theorem locPath_of_charts (h : ∀ p : Z, ∃ e : OpenPartialHomeomorph ℂ Z, p ∈ e.target) :
    LocallyPathConnectedSpace Z := by
  refine locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.2 fun p u hu pu => ?_
  obtain ⟨e, hp⟩ := h p
  have h1 : e.source ∩ e ⁻¹' u ∈ 𝓝 (e.symm p) :=
    (e.isOpen_inter_preimage hu).mem_nhds ⟨e.map_target hp, by simpa [e.right_inv hp] using pu⟩
  obtain ⟨r, hr, k⟩ := Metric.mem_nhds_iff.1 h1
  have pc : IsPathConnected (e '' ball (e.symm p) r) :=
    ((convex_ball _ r).isPathConnected ⟨_, mem_ball_self hr⟩).image'
      (e.continuousOn.mono fun z hz => (k hz).1)
  have nb : e '' ball (e.symm p) r ∈ 𝓝 p := by
    have := e.image_mem_nhds (e.map_target hp) (ball_mem_nhds _ hr)
    rwa [e.right_inv hp] at this
  refine mem_of_superset nb fun q hq => (pc.joinedIn _ (mem_of_mem_nhds nb) _ hq).mono ?_
  rintro _ ⟨z, hz, rfl⟩
  exact (k hz).2

end MumfordTateTateForms.V

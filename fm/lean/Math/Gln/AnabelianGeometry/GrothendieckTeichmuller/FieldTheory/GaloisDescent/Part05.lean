import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Algebra

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

section
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

private theorem mv_mem {p : C(Y, X)} {g : G X} {r s : Y} (h : MovesInCover p g r s) : g ∈ P (p r) (p s) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact P.map p ha

private theorem mv_one (p : C(Y, X)) (r : Y) : MovesInCover p 1 r r := ⟨1, P.one r, map_one _⟩

private theorem mv_inv {p : C(Y, X)} {g : G X} {r s : Y} (h : MovesInCover p g r s) : MovesInCover p g⁻¹ s r := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a⁻¹, P.inv ha, map_inv _ _⟩

private theorem mv_mul {p : C(Y, X)} {g h : G X} {r s t : Y} (h2 : MovesInCover p h s t) (h1 : MovesInCover p g r s) :
    MovesInCover p (h * g) r t := by
  obtain ⟨a, ha, rfl⟩ := h1
  obtain ⟨b, hb, rfl⟩ := h2
  exact ⟨b * a, P.mul hb ha, map_mul _ _ _⟩

private theorem mv_closed (p : C(Y, X)) (r s : Y) : IsClosed {g | MovesInCover p g r s} :=
  ((P.compact r s).image (profinitePathMap p).continuous).isClosed

private theorem mv_uniq (c : C1) {p : C(Y, X)} (hp : IsFiniteCovering p) {g : G X} {r s s' : Y}
    (e : p s = p s') (h : MovesInCover p g r s) (h' : MovesInCover p g r s') : s = s' :=
  (c X Y p hp r (p s) g (mv_mem h)).unique ⟨rfl, h⟩ ⟨e.symm, h'⟩

private theorem mv_ex (c : C1) {p : C(Y, X)} (hp : IsFiniteCovering p) {g : G X} {r : Y} {x y : X}
    (e : p r = x) (h : g ∈ P x y) : ∃ s, p s = y ∧ MovesInCover p g r s :=
  (c X Y p hp r y g (e ▸ h)).exists

private theorem mv_sheet (p : C(Y, X)) (e : OpenPartialHomeomorph Y X) (he : (p : Y → X) = e)
    {V : Set X} (hV : V ⊆ e.target) {a b : V} (γ : Path a b) :
    MovesInCover p (cls (γ.map continuous_subtype_val)) (e.symm a) (e.symm b) := by
  have hσ : Continuous (fun v : V => e.symm v.1) :=
    continuousOn_iff_continuous_domRestrict.1 (e.continuousOn_symm.mono hV)
  refine ⟨cls (γ.map hσ), cls_mem _, ?_⟩
  rw [gmap_cls_eq_cls_map]
  refine cls_congr _ _ fun s => ?_
  change p (e.symm (γ s).1) = (γ s).1
  rw [he]
  exact e.right_inv (hV (γ s).2)

private theorem mv_all (c : C1) {p : C(Y, X)} {q : C(Z, X)} {u : X} {β : Y → Z} {A : Set (G X)}
    (hp : IsFiniteCovering p) (hA : ProfiniteFundamentalGroup u = (Subgroup.closure A).topologicalClosure)
    (h : ∀ g ∈ A, ∀ r s, p r = u → p s = u → MovesInCover p g r s → MovesInCover q g (β r) (β s))
    {g : G X} {r s : Y} (hr : p r = u) (hs : p s = u) (m : MovesInCover p g r s) : MovesInCover q g (β r) (β s) := by
  let R : Set (G X) := P u u ∩ ⋂ r ∈ p ⁻¹' {u}, ⋃ s ∈ p ⁻¹' {u},
    ({g | MovesInCover p g r s} ∩ {g | MovesInCover q g (β r) (β s)})
  have hc : IsClosed R := (P.closed u u).inter (isClosed_biInter fun r _ =>
    (hp.2 u).isClosed_biUnion fun s _ => (mv_closed p r s).inter (mv_closed q _ _))
  have hR : ∀ g, g ∈ R ↔ g ∈ P u u ∧
      ∀ r s, p r = u → p s = u → MovesInCover p g r s → MovesInCover q g (β r) (β s) := by
    intro g
    refine and_congr_right fun hg => ?_
    simp only [Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro H r s hr hs m
      obtain ⟨s', hs', m1, m2⟩ := H r hr
      have : s' = s := mv_uniq c hp (Eq.trans hs' hs.symm) m1 m
      exact this ▸ m2
    · intro H r hr
      obtain ⟨s, hs, m⟩ := mv_ex c hp hr hg
      exact ⟨s, hs, m, H r s hr hs m⟩
  have hsub : ((Subgroup.closure A : Subgroup (G X)) : Set (G X)) ⊆ R := by
    intro g hg
    rw [hR]
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      refine ⟨mem_Pi.1 ?_, h g hg⟩
      rw [hA]
      exact Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hg)
    | one =>
      refine ⟨P.one u, fun r s hr hs m => ?_⟩
      rw [mv_uniq c hp (hs.trans hr.symm) m (mv_one p r)]
      exact mv_one q _
    | mul a b _ _ ha hb =>
      refine ⟨P.mul ha.1 hb.1, fun r s hr hs m => ?_⟩
      obtain ⟨t, ht, m1⟩ := mv_ex c hp hr hb.1
      have m2 := mv_mul m (mv_inv m1)
      rw [mul_inv_cancel_right] at m2
      exact mv_mul (ha.2 t s ht hs m2) (hb.2 r t hr ht m1)
    | inv a _ ha =>
      refine ⟨P.inv ha.1, fun r s hr hs m => ?_⟩
      have m1 := mv_inv m
      rw [inv_inv] at m1
      exact mv_inv (ha.2 s r hs hr m1)
  have hg : g ∈ ProfiniteFundamentalGroup u := mem_Pi.2 (by have := mv_mem m; rwa [hr, hs] at this)
  rw [hA] at hg
  exact ((hR g).1 (closure_minimal hsub hc hg)).2 r s hr hs m
end

theorem b1_fibreMapExtendsOfInputs : fibreMapExtendsOfInputs := by
  intro c X Y Z _ _ _ _ p q u β A hN hp hq hA hβ h
  have base : ∀ y : Y, ∃ g r, p r = u ∧ MovesInCover p g r y := fun y => by
    obtain ⟨r, hr, m⟩ := mv_ex c hp rfl (cls_mem (PathConnectedSpace.somePath (p y) u))
    exact ⟨_, r, hr, mv_inv m⟩
  have ex : ∀ y : Y, ∃ z, q z = p y ∧ ∀ g r, p r = u → MovesInCover p g r y → MovesInCover q g (β r) z := by
    intro y
    obtain ⟨g0, r0, h0, m0⟩ := base y
    obtain ⟨z, hz, n0⟩ := mv_ex c hq ((hβ r0 h0).trans h0.symm) (mv_mem m0)
    refine ⟨z, hz, fun g r hr m => ?_⟩
    have := mv_mul n0 (mv_all c hp hA h hr h0 (mv_mul (mv_inv m0) m))
    rwa [mul_inv_cancel_left] at this
  choose k hk hm using ex
  have tr : ∀ g y y', MovesInCover p g y y' → MovesInCover q g (k y) (k y') := by
    intro g y y' m
    obtain ⟨g0, r0, h0, m0⟩ := base y
    have := mv_mul (hm y' _ r0 h0 (mv_mul m m0)) (mv_inv (hm y _ r0 h0 m0))
    rwa [mul_inv_cancel_right] at this
  have hc : Continuous k := by
    refine continuous_iff_continuousAt.2 fun y0 => ?_
    obtain ⟨d, hd, ed⟩ := hp.1.isLocalHomeomorph y0
    obtain ⟨e, he, ee⟩ := hq.1.isLocalHomeomorph (k y0)
    have t1 : p y0 ∈ d.target := by rw [ed]; exact d.map_source hd
    have t2 : p y0 ∈ e.target := by rw [← hk, ee]; exact e.map_source he
    obtain ⟨V, hV, ho, hx, hs⟩ := hN (p y0) _ ((d.open_target.inter e.open_target).mem_nhds ⟨t1, t2⟩)
    have c1 : ContinuousAt (fun y => e.symm (p y)) y0 :=
      ContinuousAt.comp (e.continuousAt_symm t2) p.continuous.continuousAt
    refine c1.congr ?_
    filter_upwards [d.open_source.mem_nhds hd, (ho.preimage p.continuous).mem_nhds hx] with y h1 h2
    let γ := PathConnectedSpace.somePath (⟨p y0, hx⟩ : V) ⟨p y, h2⟩
    have m1 := mv_sheet p d ed (fun x hx => (hV hx).1) γ
    have m2 := mv_sheet q e ee (fun x hx => (hV hx).2) γ
    have a1 : d.symm (p y0) = y0 := by rw [ed]; exact d.left_inv hd
    have a2 : d.symm (p y) = y := by rw [ed]; exact d.left_inv h1
    have a3 : e.symm (p y0) = k y0 := by rw [← hk, ee]; exact e.left_inv he
    have a4 : q (e.symm (p y)) = q (k y) := by rw [hk, ee]; exact e.right_inv (hV h2).2
    dsimp only at m1 m2
    rw [a1, a2] at m1
    rw [a3] at m2
    exact mv_uniq c hq a4 m2 (tr _ _ _ m1)
  refine ⟨⟨k, hc⟩, hk, fun r hr => ?_⟩
  exact mv_uniq c hq ((hk r).trans (hr.trans (hβ r hr).symm)) (hm r 1 r hr (mv_one p r)) (mv_one q _)

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

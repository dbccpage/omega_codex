import Gln.AnabelianGeometry.ReciprocityLaw.Local.PadicGaloisGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalData

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj as_NE)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll yG prV)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open scoped Pointwise

namespace NodalOfGraph

section group
variable {Δ : Type} [Group Δ]

theorem smul_eq_iff (φ : MulAut Δ) (A B : Subgroup Δ) : φ • A = B ↔ ∀ d, d ∈ A ↔ φ d ∈ B := by
  rw [smul_eq_iff_eq_inv_smul, Subgroup.ext_iff]
  simp only [Subgroup.mem_inv_pointwise_smul_iff, MulAut.smul_def]

variable [TopologicalSpace Δ] [IsTopologicalGroup Δ] {g : ℕ} (G : StableGraph Δ g)

theorem map_procyclicClosure [CompactSpace Δ] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] (f : Δ →* H) (hf : Continuous f) (x : Δ) : (procyclicClosure x).map f = procyclicClosure (f x) := by
  refine SetLike.coe_injective ?_
  simp only [procyclicClosure, Subgroup.coe_map, Subgroup.topologicalClosure_coe]
  rw [← hf.isClosedMap.closure_image_eq_of_continuous hf, ← MonoidHom.map_zpowers, Subgroup.coe_map]

def graph : CuspidalGraphOfGroups Δ G.k 0 where
  r := G.r
  D := G.group
  vx b := G.vertex (Equiv.sumEmpty _ _ b)
  y b := G.loop (Equiv.sumEmpty _ _ b)
  hy _ := (G.loop _).2
  t := G.path
  gv := G.genus
  nv v := (G.surface v).choose
  α v := (G.surface v).choose_spec.choose_spec.choose
  β v := (G.surface v).choose_spec.choose_spec.choose_spec.choose
  z v := (G.surface v).choose_spec.choose_spec.choose_spec.choose_spec.choose
  ev v := (G.surface v).choose_spec.choose.trans <|
    (Equiv.sumEmpty _ (Fin 0)).symm.subtypeEquiv fun _ => Iff.rfl

theorem graph_universal : PresAll (graph G) := G.universal

theorem graph_surface [CompactSpace Δ] [T2Space Δ] : HasHyperbolicVertexGroups (graph G) (nl Δ) := by
  refine ⟨fun v => ?_, G.glue, fun j => j.elim0⟩
  obtain ⟨h₁, h₂, h₃⟩ := (G.surface v).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have : CompactSpace ((graph G).D v) := isCompact_iff_compactSpace.1 (G.isClosed v).isCompact
  let f := ((graph G).D v).subtype.compLeft (Fin ((graph G).nv v))
  have hf : Continuous f := continuous_pi fun j => (continuous_apply j).subtype_val
  exact ⟨G.isClosed v, h₁, Charts.presentation_iff.1 h₂,
    Subgroup.map_injective (f := f) Subtype.val_injective.comp_left <|
      (map_procyclicClosure f hf _).trans (h₃.trans (map_procyclicClosure f hf _).symm)⟩

end group

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K] {X : Extension K} {c : Chart p X}
  {k g : ℕ} {L : IntermediateField K (AlgebraicClosure K)}

theorem compactSpace_ker (c : Chart p X) : CompactSpace c.π.ker :=
  isCompact_iff_compactSpace.1 (isClosed_singleton.preimage c.continuous).isCompact

theorem mem_sup_ker (A : Subgroup X.E) (e : X.E) : e ∈ A ⊔ c.π.ker ↔ ∃ d ∈ c.π.ker, d * e ∈ A := by
  rw [sup_comm, Subgroup.mem_sup_of_normal_left]
  constructor
  · rintro ⟨d, hd, a, ha, rfl⟩
    exact ⟨d⁻¹, inv_mem hd, by simpa using ha⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨d⁻¹, inv_mem hd, _, h, by simp⟩

theorem keeps_cusps {G : CuspidalGraphOfGroups c.π.ker k 0} {v} [CompactSpace (VertexStabiliser₂ G v)]
    (hker : VertexStabiliser₂ G v ⊓ c.π.ker = (G.D v).map c.π.ker.subtype) (e : VertexStabiliser₂ G v) (i) :
    ∃ d, procyclicClosure (e * inc G v (yG G v i) * e⁻¹) = procyclicClosure (inc G v (d * yG G v i * d⁻¹)) := by
  have := compactSpace_ker c
  obtain ⟨d, hd, h₁, h₂⟩ := (mem_sup_ker _ _).1 (Subgroup.mem_iInf.1 e.2.1 (G.ev v i).1)
  rw [(G.ev v i).2] at h₁
  obtain ⟨d, hv, rfl⟩ := hker.le ⟨⟨Subgroup.mem_iInf.2 fun _ => Subgroup.mem_sup_right hd,
    (mul_mem_cancel_right (H := ExtensionNormaliser c.π (G.D v)) e.2.2).1 h₁⟩, hd⟩
  refine ⟨⟨d, hv⟩⁻¹, Subgroup.map_injective (VertexStabiliser₂ G v).subtype_injective ?_⟩
  have h : procyclicClosure (MulAut.conjNormal ((d : X.E) * e) (G.y (G.ev v i).1)) =
      procyclicClosure (G.y (G.ev v i).1) := (AbsoluteGrothendieck.MarkedGraphOfGroups.as_NE_cyc _ _).1 h₂
  let f := c.π.ker.subtype.comp (MulAut.conj d⁻¹).toMonoidHom
  have hf : Continuous f := (IsTopologicalGroup.continuous_conj d⁻¹).subtype_val
  replace h := congrArg (Subgroup.map f) h
  rw [map_procyclicClosure f hf, map_procyclicClosure f hf] at h
  rw [map_procyclicClosure _ continuous_subtype_val, map_procyclicClosure _ continuous_subtype_val]
  refine Eq.trans (congrArg procyclicClosure ?_) h
  change (e : X.E) * G.y (G.ev v i).1 * (e : X.E)⁻¹ =
    (d : X.E)⁻¹ * (d * e * G.y (G.ev v i).1 * ((d : X.E) * e)⁻¹) * (d : X.E)⁻¹⁻¹
  group

theorem range_eq {G : CuspidalGraphOfGroups c.π.ker k 0} {v} (hE : E1 G = L.fixingSubgroup.comap X.proj)
    (hker : VertexStabiliser₂ G v ⊓ c.π.ker = (G.D v).map c.π.ker.subtype) {Y : Extension L}
    {τ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure K} {j : Y.E →* X.E}
    (hτ : ∀ y z, τ (Y.proj y z) = X.proj (j y) (τ z)) (hΔ : Y.Δ.map j = (G.D v).map c.π.ker.subtype) :
    j.range = VertexStabiliser₂ G v ∧ (VertexStabiliser₂ G v).map c.π = (E1 G).map c.π := by
  have mem (y) : j y ∈ VertexStabiliser₂ G v := by
    refine ⟨hE.ge fun z => ?_, ?_⟩
    · simpa using (hτ y (algebraMap L _ z)).symm
    · change j y ∈ ExtensionNormaliser c.π (G.D v)
      rw [ExtensionNormaliser, ← hΔ]
      exact Subgroup.le_normalizer_map j ⟨y, Y.Δ.normalizer_eq_top.ge trivial, rfl⟩
  have lift (e) (he : e ∈ E1 G) : ∃ y, (j y)⁻¹ * e ∈ c.π.ker := by
    obtain ⟨y, hy⟩ := Y.surjective (τ.autCongr.symm (L.fixingSubgroupEquiv ⟨_, hE.le he⟩))
    refine ⟨y, c.ker.ge (X.proj.eq_iff.1 (AlgEquiv.ext (τ.surjective.forall.2 fun z => ?_)))⟩
    rw [← hτ, hy]
    exact (τ.apply_symm_apply _).symm
  refine ⟨le_antisymm (Set.range_subset_iff.2 mem) fun e he => ?_,
    le_antisymm (Subgroup.map_mono inf_le_left) ?_⟩
  · obtain ⟨y, hy⟩ := lift e he.1
    obtain ⟨d, -, hd⟩ := hΔ.ge (hker.le ⟨(VertexStabiliser₂ G v).mul_mem (inv_mem (mem y)) he, hy⟩)
    exact ⟨y * d, by simp [hd]⟩
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨y, hy⟩ := lift e he
    exact ⟨_, mem y, (c.π.eq_iff.2 hy).symm⟩

theorem vertex (ascends : CurveAscends p) (hp : p ≠ 2) {G : CuspidalGraphOfGroups c.π.ker k 0} {v} (hS : HasHyperbolicVertexGroups G (nl _))
    (hopen : IsOpen (E1 G : Set X.E)) (hker : VertexStabiliser₂ G v ⊓ c.π.ker = (G.D v).map c.π.ker.subtype)
    (hmap : (VertexStabiliser₂ G v).map c.π = (E1 G).map c.π) {Y : Extension L} (M : Y.Model L)
    {τ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure K} {j : Y.E →* X.E} (hc : Continuous j)
    (hj : Function.Injective j) (hτ : ∀ y z, τ (Y.proj y z) = X.proj (j y) (τ z))
    (hrange : j.range = VertexStabiliser₂ G v) (hcusps : Subgroup.map j '' Y.cuspGroups =
      {I | ∃ i d, I = procyclicClosure (inc G v (d * yG G v i * d⁻¹) : X.E)}) :
    AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.IsQuotE p (inc G v) (prV G v) (yG G v) (G.gv v) True := by
  have := compactSpace_ker c
  obtain ⟨closed, hyperbolic, presentation, loops⟩ := hS.1 v
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 closed.isCompact
  obtain ⟨J, hJ⟩ : ∃ J : VertexStabiliser₂ G v ≃ₜ* Y.E, ∀ e, j (J e) = e := by
    let J := (MonoidHom.ofInjective hj).trans (MulEquiv.subgroupCongr hrange)
    have h : Continuous J.toEquiv := hc.subtype_mk _
    exact ⟨⟨J.symm, h.continuous_symm_of_equiv_compact_to_t2, h⟩,
      fun e => congrArg Subtype.val (J.apply_symm_apply e)⟩
  have : CompactSpace (VertexStabiliser₂ G v) := J.symm.toHomeomorph.compactSpace
  refine ascends hp L Y _ _ _ _ _ _ _ _ _ _ _ ?_ hyperbolic presentation loops (keeps_cusps hker) M
  refine
    { θ := τ.toRingEquiv.trans c.θ.toRingEquiv
      j := J
      isOpen := ?_
      continuous_ι := continuous_subtype_val.subtype_val.subtype_mk _
      injective := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun e : VertexStabiliser₂ G v => e.1) h))
      range := ?_
      continuous_π := (c.continuous.comp continuous_subtype_val).subtype_val.subtype_mk _
      surjective := MonoidHom.rangeRestrict_surjective _
      apply := fun e z => (congrArg c.θ (hτ _ z)).trans (by rw [hJ]; exact c.apply _ _)
      cuspGroups := (Subgroup.map_injective hj).image_injective (hcusps.trans ?_) }
  · rw [prj, MonoidHom.range_comp, MonoidHom.range_comp, Subgroup.range_subtype, hmap]
    exact c.isOpen.isOpenMap_subtype_val _ <| (MonoidHom.isOpenQuotientMap_of_isQuotientMap
      (c.continuous.isClosedMap.isQuotientMap c.continuous c.surjective)).isOpenMap _ hopen
  · rw [prV, MonoidHom.ker_rangeRestrict]
    refine le_antisymm ?_ fun e he => ?_
    · rintro _ ⟨d, rfl⟩
      exact congrArg Subtype.val (MonoidHom.mem_ker.1 d.1.2)
    · obtain ⟨d, hd, h⟩ := hker.le ⟨e.2, Subtype.ext he⟩
      exact ⟨⟨d, hd⟩, Subtype.ext h⟩
  · have h (e) : (procyclicClosure (J e)).map j = procyclicClosure (e : X.E) := by rw [map_procyclicClosure j hc, hJ]
    ext I
    constructor
    · rintro ⟨i, d, rfl⟩
      exact ⟨_, ⟨i, d, rfl⟩, h _⟩
    · rintro ⟨_, ⟨i, d, rfl⟩, rfl⟩
      exact ⟨i, d, h _⟩

variable {G : StableGraph c.π.ker g}

theorem fixing_eq (hG : G.IsOfCurves L) : E1 (graph G) = L.fixingSubgroup.comap X.proj := by
  ext e
  rw [Subgroup.mem_comap, ← hG.fixes, E1, Subgroup.mem_iInf]
  refine (Equiv.sumEmpty _ _).forall_congr fun b => ?_
  simp only [mem_sup_ker, StableGraph.Moves, smul_eq_iff, Subgroup.mem_inf, as_NE]
  rfl

theorem nodal (model : CurveIffModel) (ascends : CurveAscends p) (hp : p ≠ 2) (hG : G.IsOfCurves L) :
    AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.LeglessNodalConclusion p c.π g (graph G) := by
  have := compactSpace_ker c
  have := hG.finite
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hE := fixing_eq hG
  have hopen : IsOpen (E1 (graph G) : Set X.E) := hE ▸ L.fixingSubgroup_isOpen.preimage X.continuous
  obtain ⟨rigid, connected, -⟩ := AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.graphOfProfiniteGroups_rigid_holds p (AbsoluteGrothendieck.NodalCurveGraphOfGroups.cusp_groups_holds p) AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.closedProfiniteNodalTheorem_Con
    AbsoluteGrothendieck.NodalCurveGraphOfGroups.graphOfGroups_covering_holds (AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.closedProfiniteNodalTheorem_Cpl p) hp _ _ _ _ _ rfl G.pos (graph_surface G) (graph_universal G)
  have hker := AbsoluteGrothendieck.NodalCurveGraphOfGroups.am_ker rigid.1
  choose Y τ j curve hc hj hτ hΔ hcusps using hG.curve
  have hrange (v) := range_eq hE (hker v) (hτ v) (hΔ v)
  refine ⟨G.pos, graph_surface G, connected, G.sum_genus, graph_universal G, G.rigid, fun e b => ?_,
    hopen, hE ▸ ((InfiniteGalois.normal_iff_isGalois L).2 hG.galois).comap _,
    fun v => ⟨(hrange v).2, hker v⟩, fun v => ?_⟩
  · obtain ⟨h, d, hd, h₁, h₂⟩ := hG.moves e (Equiv.sumEmpty _ _ b)
    have onto {A B : Subgroup c.π.ker} (h : (MulAut.conjNormal (d * e) : MulAut c.π.ker) • A = B) :
        AbsoluteGrothendieck.ProfiniteNodalTheorem.Onto (MulAut.conjNormal e) ⟨d, hd⟩⁻¹ A B := fun x =>
      ((smul_eq_iff ..).1 h x).trans (Eq.to_iff (congrArg (· ∈ B) (Subtype.ext (by simp [mul_assoc]))))
    exact ⟨.inl h, _, onto h₁, onto h₂⟩
  · obtain ⟨M⟩ := (model L _).1 (curve v)
    refine vertex ascends hp (graph_surface G) hopen (hker v) (hrange v).2 M (hc v) (hj v) (hτ v)
      (hrange v).1 ((hcusps v).trans (Set.ext fun I => ⟨?_, ?_⟩))
    · rintro ⟨h, hv, d, hd, rfl⟩
      obtain ⟨i, hi⟩ := ((graph G).ev v).surjective ⟨.inl h, hv⟩
      have hy : (graph G).y ((graph G).ev v i).1 = G.loop h := by rw [hi]; rfl
      rw [← hy]
      exact ⟨i, ⟨d, hd⟩, rfl⟩
    · rintro ⟨i, d, rfl⟩
      exact ⟨_, ((graph G).ev v i).2, d, d.2, rfl⟩

end NodalOfGraph

theorem nodal_of_isGraphOfCurves {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K]
    {X : Extension K} {g : ℕ} (model : CurveIffModel) (ascends : CurveAscends p) (hp : p ≠ 2)
    (c : Chart p X) (h : X.IsGraphOfCurves g) :
    ∃ (k : ℕ) (G : CuspidalGraphOfGroups c.π.ker k 0), AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.LeglessNodalConclusion p c.π g G := by
  obtain ⟨G, L, hG⟩ := h
  suffices h : ∀ (Δ : Subgroup X.E) [Δ.Normal] (G : StableGraph Δ g), c.π.ker = Δ → G.IsOfCurves L →
    ∃ (k : ℕ) (G : CuspidalGraphOfGroups c.π.ker k 0), AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.LeglessNodalConclusion p c.π g G from h _ G c.ker hG
  rintro _ _ G rfl hG
  exact ⟨_, _, NodalOfGraph.nodal model ascends hp hG⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local

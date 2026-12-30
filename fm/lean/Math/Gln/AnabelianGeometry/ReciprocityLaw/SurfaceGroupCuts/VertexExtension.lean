import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Levels

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Vertex
open Filter Topology MulAut

section groups
variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

theorem exists_edge (Γ : Cut G) (e : Γ.Edge) (v : Γ.Vertex) : ∃ f, Γ.vertex (.inl f) = v := by
  classical
  by_contra! h
  let q (w : Γ.Vertex) : ℤˣ := if w = v then -1 else 1
  have h1 : ((1, fun w => q w / q Γ.root) : (G →* ℤˣ) × _) = (1, 1) :=
    (Γ.universal ℤˣ 1 1 (fun _ => .const 1) (by simp)).unique
      ⟨.const 1, div_self' _, by simp, fun e => by
        simp only [q, h, ↓reduceIte, Pi.one_apply, mul_one, mul_inv_cancel, MonoidHom.one_apply]⟩
      ⟨.const 1, by simp⟩
  have h2 (w) : q w = q Γ.root := div_eq_one.1 (congrFun (congrArg Prod.snd h1) w)
  simpa [q, h] using (h2 v).trans (h2 (Γ.vertex (.inl (e, true)))).symm

theorem mem_edgeElements [IsTopologicalGroup G] (Γ : Cut G) {f : Γ.Edge × Bool} {x : G}
    (h : x ∈ procyclicClosure (Γ.loop (.inl f))) : x ∈ Γ.edgeElements := by
  obtain ⟨e, _ | _⟩ := f
  · exact ⟨e, 1, by simpa using h⟩
  · exact ⟨e, Γ.path e, by rwa [eq_inv_of_mul_eq_one_left (Γ.glue e), procyclicClosure_inv]⟩

theorem presentation_comp (e : G ≃ₜ* H) {g n : ℕ} {a b : Fin g → G} {c : Fin n → G}
    (h : IsSurfacePresentation a b c) : IsSurfacePresentation (e ∘ a) (e ∘ b) (e ∘ c) := by
  refine ⟨(Layers.Cusps.map_surfaceWord (e : G →* H)).symm.trans (by rw [h.1, map_one]),
    fun Q _ _ a' b' c' hw => ?_⟩
  obtain ⟨f, ⟨hf, h⟩, hu⟩ := h.2 Q a' b' c' hw
  refine ⟨f.comp (e.symm : H →* G), ⟨hf.comp_continuous e.symm.continuous, ?_⟩, fun f' h' => ?_⟩
  · simpa [Function.comp_def] using h
  · rw [← hu (f'.comp (e : G →* H)) ⟨h'.1.comp_continuous e.continuous, h'.2⟩]
    ext
    simp

end groups

variable {K : Type} [Field K] {X : Extension K} {Γ : Cut X.Δ} {v : Γ.Vertex}

abbrev normalizer (D : Subgroup X.Δ) : Subgroup X.E := Subgroup.normalizer (D.map X.Δ.subtype : Set X.E)

theorem mem_normalizer {D : Subgroup X.Δ} {e : X.E} :
    e ∈ normalizer D ↔ ∀ x, x ∈ D ↔ conjNormal e x ∈ D := by
  have hm (x : X.Δ) : x.1 ∈ D.map X.Δ.subtype ↔ x ∈ D := Subgroup.mem_map_iff_mem X.Δ.subtype_injective
  refine ⟨fun h x => (hm x).symm.trans ((h x).trans (hm (conjNormal e x))), fun h x => ?_⟩
  by_cases hx : x ∈ X.Δ
  · exact (hm ⟨x, hx⟩).trans ((h _).trans (hm _).symm)
  · exact iff_of_false (fun h => hx (Subgroup.map_subtype_le D h))
      fun h => hx (by simpa using Subgroup.map_subtype_le D h)

theorem isClosed_normalizer {D : Subgroup X.Δ} (hD : IsClosed (D : Set X.Δ)) :
    IsClosed (normalizer D : Set X.E) := by
  have h : ∀ e ∈ (normalizer D).topologicalClosure, ∀ x ∈ D, conjNormal e x ∈ D := fun e he x hx =>
    closure_minimal (t := {e | conjNormal e x ∈ D}) (fun e he => (mem_normalizer.1 he x).1 hx)
      (hD.preimage (Continuous.subtype_mk (f := fun e => e * x.1 * e⁻¹) (by fun_prop) _)) he
  exact isClosed_of_closure_subset fun e (he : e ∈ (normalizer D).topologicalClosure) =>
    mem_normalizer.2 fun x => ⟨h e he x, fun hx => by simpa using h _ (inv_mem he) _ hx⟩

theorem isOpen_stabilizer (hΓ : X.Keeps Γ) (v : Γ.Vertex) :
    IsOpen (((normalizer (Γ.group v)).map X.proj).comap X.proj : Set X.E) := by
  obtain ⟨f, rfl⟩ := exists_edge Γ hΓ.edge.some v
  choose w d h using fun e => hΓ.kept e (.inl f)
  have h (e x) : x ∈ Γ.group (Γ.vertex (.inl f)) ↔ conjNormal (d e * e) x ∈ Γ.group (Γ.vertex (w e)) := by
    simpa [conjNormal_val] using (h e x).1
  set R := ((normalizer (Γ.group (Γ.vertex (.inl f)))).map X.proj).comap X.proj
  have hR (e e') (he : w e = w e') : e⁻¹ * e' ∈ R := by
    refine ⟨(d e * e)⁻¹ * (d e' * e'), mem_normalizer.2 fun x => ?_, ?_⟩
    · rw [h e', h e, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel_left, he]
    · simp [MonoidHom.mem_ker.1 (d _).2]
  have : Finite (X.E ⧸ R) := .of_injective (fun q => w q.out) fun q q' h => by
    simpa using QuotientGroup.eq.2 (hR _ _ h)
  have := R.finiteIndex_of_finite_quotient
  exact R.isOpen_of_isClosed_of_finiteIndex
    (((isClosed_normalizer (Γ.isClosed _)).isCompact.image X.continuous).isClosed.preimage X.continuous)

theorem exists_vertexNormalizer [NumberField K] (hΓ : X.Keeps Γ) (hr : Γ.IsRigid) (v : Γ.Vertex) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (X' : Extension L)
      (M : X.VertexNormalizer Γ v X'), IsOpenMap (X.proj.comp M.map) := by
  obtain ⟨Y, hY⟩ := X.exists_level ⟨_, isOpen_stabilizer hΓ v⟩
  let N := normalizer (Γ.group v)
  let i : N →* Y.R := N.subtype.codRestrict Y.R fun e => by rw [hY]; exact ⟨e, e.2, rfl⟩
  have hD (x : X.Δ) (hx : x ∈ Γ.group v) : x.1 ∈ N := Subgroup.le_normalizer ⟨x, hx, rfl⟩
  let X' : Extension Y.L :=
    { E := N
      compact := isCompact_iff_compactSpace.1 (isClosed_normalizer (Γ.isClosed v)).isCompact
      proj := Y.proj.comp i
      continuous := Y.continuous_proj.comp (continuous_subtype_val.subtype_mk _)
      surjective := Y.surjective.forall.2 fun r => by
        obtain ⟨e, he, h⟩ := hY.le r.2
        exact ⟨⟨e, he⟩, Y.restrict_injective
          ((Y.restrict_proj _).trans (h.trans (Y.restrict_proj r).symm))⟩
      cuspGroups := Subgroup.map N.subtype ⁻¹' {I | ∃ f, Γ.vertex f = v ∧ ∃ d ∈ Γ.group v,
        I = procyclicClosure ((d * Γ.loop f * d⁻¹ : X.Δ) : X.E)} }
  refine ⟨Y.L, _, Y.numberField, _, X', ⟨Y.τ, N.subtype, continuous_subtype_val, N.subtype_injective,
    fun e => Y.proj_apply (i e), N.range_subtype, le_antisymm ?_ ?_, Set.image_preimage_eq_of_subset ?_⟩, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    exact ⟨⟨_, (Y.mem_ker_proj (i e)).1 he⟩,
      (hr.vertex v v _ fun x hx => (mem_normalizer.1 e.2 x).1 hx).2, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, hD x hx⟩, (Y.mem_ker_proj _).2 x.2, rfl⟩
  · rintro _ ⟨f, hf, d, hd, rfl⟩
    exact ⟨_, Subgroup.map_subgroupOf_eq_of_le (procyclicClosure_le (isClosed_normalizer (Γ.isClosed v))
      (hD _ (mul_mem (mul_mem hd (hf ▸ Γ.loop_mem f)) (inv_mem hd))))⟩
  · exact (congrArg IsOpenMap (funext fun e => Y.restrict_proj (i e))).mp
      (Y.isOpenEmbedding_restrict.isOpenMap.comp X'.isOpenMap_proj)

variable {L : Type} [Field L] [Algebra K L] {X' : Extension L} (M : X.VertexNormalizer Γ v X')

def inclusion : X'.Δ →* X.Δ :=
  (M.map.comp X'.Δ.subtype).codRestrict _ fun x => Subgroup.map_subtype_le _ (M.geometric.le ⟨x, x.2, rfl⟩)

@[simp] theorem coe_inclusion (x : X'.Δ) : (inclusion M x : X.E) = M.map x := rfl

theorem continuous_inclusion : Continuous (inclusion M) :=
  (M.continuous.comp continuous_subtype_val).subtype_mk _

theorem inclusion_injective : Function.Injective (inclusion M) :=
  fun _ _ h => Subtype.ext (M.injective (congrArg Subtype.val h))

theorem range_inclusion : (inclusion M).range = Γ.group v := by
  apply Subgroup.map_injective X.Δ.subtype_injective
  rw [← M.geometric, MonoidHom.map_range]
  exact (M.map.range_comp X'.Δ.subtype).trans (by rw [Subgroup.range_subtype])

theorem inclusion_mem (x : X'.Δ) : inclusion M x ∈ Γ.group v := (range_inclusion M).le ⟨x, rfl⟩

theorem inclusion_conjNormal (e : X'.E) (x : X'.Δ) :
    inclusion M (conjNormal e x) = conjNormal (M.map e) (inclusion M x) := Subtype.ext (by simp)

theorem exists_equiv : ∃ e : Γ.group v ≃ₜ* X'.Δ, ∀ x, inclusion M (e x) = x := by
  let e := (MonoidHom.ofInjective (inclusion_injective M)).trans (.subgroupCongr (range_inclusion M))
  have he : Continuous e.toEquiv := (continuous_inclusion M).subtype_mk _
  exact ⟨⟨e.symm, he.continuous_symm_of_equiv_compact_to_t2, he⟩,
    fun x => congrArg Subtype.val (e.apply_symm_apply x)⟩

theorem mem_cuspGroups {I : Subgroup X'.E} : I ∈ X'.cuspGroups ↔ ∃ f, Γ.vertex f = v ∧
    ∃ d ∈ Γ.group v, I.map M.map = procyclicClosure ((d * Γ.loop f * d⁻¹ : X.Δ) : X.E) := by
  rw [← (Subgroup.map_injective M.injective).mem_set_image, M.cuspGroups]
  rfl

theorem mem_cuspidal (hr : Γ.IsRigid) {x : X'.Δ} (h1 : x ≠ 1) {f} {d : X.Δ}
    (h : inclusion M x ∈ procyclicClosure (d * Γ.loop f * d⁻¹)) : x.1 ∈ X'.cuspidal := by
  obtain ⟨f', hf, d', hd, he⟩ := hr.flag v f d _ (inclusion_mem M x)
    ((map_ne_one_iff _ (inclusion_injective M)).2 h1) h
  obtain ⟨I, hI, hm⟩ := M.cuspGroups.ge ⟨f', hf, d', hd, rfl⟩
  exact ⟨I, hI, (Subgroup.mem_map_iff_mem M.injective).1 (hm.ge (coe_mem_procyclicClosure.2 (he.le h)))⟩

include M in
theorem exists_hasType : ∃ g n, 2 < 2 * g + n ∧ X'.HasType g n := by
  obtain ⟨g, n, a, b, c, flag, hg, hp, hc⟩ := Γ.piece v
  obtain ⟨e, he⟩ := exists_equiv M
  refine ⟨g, n, hg, _, _, _, presentation_comp e hp, Set.ext fun I => (mem_cuspGroups M).trans ?_⟩
  have key (i) (d : Γ.group v) : I = procyclicClosure (e d * e (c i) * (e d)⁻¹).1 ↔
      I.map M.map = procyclicClosure (d.1 * c i * d.1⁻¹).1 := by
    rw [← (Subgroup.map_injective M.injective).eq_iff, map_procyclicClosure _ M.continuous, ← coe_inclusion]
    simp only [map_mul, map_inv, he]
  constructor
  · rintro ⟨f, hf, d, hd, h⟩
    obtain ⟨t, ht, hl⟩ := hc (flag.symm ⟨f, hf⟩)
    rw [flag.apply_symm_apply] at hl
    exact ⟨_, _, (key (flag.symm ⟨f, hf⟩) ⟨_, mul_mem hd ht⟩).2 (by simpa [hl, mul_assoc] using h)⟩
  · rintro ⟨i, d, h⟩
    obtain ⟨d, rfl⟩ := e.surjective d
    obtain ⟨t, ht, hl⟩ := hc i
    exact ⟨_, (flag i).2, _, mul_mem d.2 (inv_mem ht), by simpa [hl, mul_assoc] using (key i d).1 h⟩

include M in
theorem isHyperbolic (hΓ : X.Keeps Γ) (hr : Γ.IsRigid) : X'.IsHyperbolic := by
  refine ⟨exists_hasType M, fun e x hx => ?_⟩
  obtain rfl | h1 := eq_or_ne x 1
  · simpa using hx
  obtain ⟨I, hI, hx⟩ := hx
  obtain ⟨f, -, d, -, h⟩ := (mem_cuspGroups M).1 hI
  have hΔ : x ∈ X'.Δ := by
    obtain ⟨_, _, -, _, _, _, -, hc⟩ := exists_hasType M
    obtain ⟨_, _, rfl⟩ := hc.le hI
    exact procyclicClosure_le X'.isClosed_Δ (SetLike.coe_mem _) hx
  have hx : inclusion M ⟨x, hΔ⟩ ∈ procyclicClosure (d * Γ.loop f * d⁻¹) := coe_mem_procyclicClosure.1 (h.le ⟨x, hx, rfl⟩)
  obtain ⟨f', t, ht⟩ := hΓ.kept (M.map e * d) f
  refine mem_cuspidal M hr (x := conjNormal e ⟨x, hΔ⟩) (by simpa using h1) (f := f') (d := t⁻¹) ?_
  rw [mem_procyclicClosure_conj]
  convert (ht _).2.1 (mem_procyclicClosure_conj.1 hx) using 1
  exact Subtype.ext (by simp [mul_assoc])

theorem periodic_eq_empty (hΓ : X.IsCut Γ) (hr : Γ.IsRigid) (ho : IsOpenMap (X.proj.comp M.map))
    (p : ℕ) (h : X.periodic p ⊆ Γ.edgeElements) : X'.periodic p = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun y ⟨hp, hy⟩ => ?_
  obtain ⟨h1, hc, U, hU⟩ := isPeriodic_iff.1 hy
  suffices X.IsPeriodic (inclusion M y) by
    obtain ⟨_, _, h⟩ := h ⟨hp.map _ (continuous_inclusion M), this⟩
    exact hc (mem_cuspidal M hr h1 h)
  refine isPeriodic_iff.2 ⟨(map_ne_one_iff _ (inclusion_injective M)).2 h1, ?_,
    ⟨(U.toSubgroup.map (X.proj.comp M.map)).comap X.proj, (ho _ U.isOpen).preimage X.continuous⟩, ?_⟩
  · rintro ⟨I, hI, h⟩
    obtain ⟨_, _, rfl⟩ := hΓ.le hI
    exact hc (mem_cuspidal M hr h1 (coe_mem_procyclicClosure.1 h))
  · rintro e ⟨u, hu, he⟩
    obtain ⟨d, hd⟩ := hU u hu
    let t : X.Δ := ⟨e * (M.map u)⁻¹, by simp [← he]⟩
    refine ⟨t * inclusion M d, ?_⟩
    have h := conj_mem_procyclicClosure (map_mem_procyclicClosure _ (continuous_inclusion M) hd) t
    rw [← coe_mem_procyclicClosure] at h ⊢
    simpa [t, mul_assoc] using h

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Vertex

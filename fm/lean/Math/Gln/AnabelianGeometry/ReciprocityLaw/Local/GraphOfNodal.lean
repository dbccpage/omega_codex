import Gln.AnabelianGeometry.ReciprocityLaw.Local.Statements
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlaceFields

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local
open scoped Pointwise
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup)
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.NodalSurfaceGroup (nl)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups Onto yG prV)
open AbsoluteGrothendieck.ClosedProfiniteNodalTheorem (LeglessNodalConclusion)

namespace GraphOfNodal

section groups
variable {F H : Type} [Group F] [Group H]

theorem smul_eq_iff (φ : MulAut F) (A B : Subgroup F) : φ • A = B ↔ ∀ d, d ∈ A ↔ φ d ∈ B := by
  rw [smul_eq_iff_eq_inv_smul, SetLike.ext_iff]
  exact forall_congr' fun d => iff_congr Iff.rfl Subgroup.mem_inv_pointwise_smul_iff

theorem mem_sup_normal (A N : Subgroup F) [N.Normal] (e : F) : e ∈ A ⊔ N ↔ ∃ d ∈ N, d * e ∈ A := by
  rw [sup_comm, Subgroup.mem_sup_of_normal_left]
  constructor
  · rintro ⟨d, hd, a, ha, rfl⟩
    exact ⟨d⁻¹, inv_mem hd, by rwa [inv_mul_cancel_left]⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨d⁻¹, inv_mem hd, _, h, inv_mul_cancel_left d e⟩

theorem mem_normalizer_map {N : Subgroup F} [N.Normal] (D : Subgroup N) (e : F) :
    e ∈ Subgroup.normalizer (D.map N.subtype : Set F) ↔ (MulAut.conjNormal e : MulAut N) • D = D := by
  have key (d : N) : (d : F) ∈ D.map N.subtype ↔ d ∈ D := Subgroup.mem_map_iff_mem N.subtype_injective
  rw [smul_eq_iff, Subgroup.mem_normalizer_iff]
  refine ⟨fun h d => (key d).symm.trans ((h d).trans (key (MulAut.conjNormal e d))), fun h x => ?_⟩
  by_cases hx : x ∈ N
  · exact (key ⟨x, hx⟩).trans ((h _).trans (key _).symm)
  · refine iff_of_false (fun k => hx (Subgroup.map_subtype_le D k)) fun k => hx ?_
    simpa [mul_assoc] using ‹N.Normal›.conj_mem _ (Subgroup.map_subtype_le D k) e⁻¹

theorem smul_eq_of_onto {N : Subgroup F} [N.Normal] {A B : Subgroup N} {e : F} {f : N}
    (h : Onto (MulAut.conjNormal e) f A B) :
    (MulAut.conjNormal ((f : F)⁻¹ * e) : MulAut N) • A = B := by
  refine (smul_eq_iff ..).2 fun d => (h d).trans (iff_of_eq (congrArg (· ∈ B) (Subtype.ext ?_)))
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
  group

variable [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace H] [IsTopologicalGroup H]

theorem isClosed_normalizer {D : Subgroup F} (hD : IsClosed (D : Set F)) :
    IsClosed (Subgroup.normalizer (D : Set F) : Set F) := by
  have : (Subgroup.normalizer (D : Set F) : Set F) =
      ⋂ d ∈ D, (fun e => e * d * e⁻¹) ⁻¹' D ∩ (fun e => e⁻¹ * d * e) ⁻¹' D := by
    ext e
    rw [Set.mem_iInter₂]
    exact ⟨fun h d hd => ⟨(Subgroup.mem_normalizer_iff.1 h d).1 hd,
      (Subgroup.mem_normalizer_iff''.1 h d).1 hd⟩, fun h => Subgroup.mem_normalizer_iff.2 fun d =>
        ⟨fun hd => (h d hd).1, fun hd => by simpa [mul_assoc] using (h _ hd).2⟩⟩
  rw [this]
  exact isClosed_iInter fun d => isClosed_iInter fun _ =>
    (hD.preimage (by fun_prop)).inter (hD.preimage (by fun_prop))

variable [CompactSpace F] [T2Space H]

theorem map_procyclicClosure (f : F →* H) (hf : Continuous f) (x : F) :
    (procyclicClosure x).map f = procyclicClosure (f x) := by
  apply SetLike.coe_injective
  rw [procyclicClosure, procyclicClosure, Subgroup.coe_map, Subgroup.topologicalClosure_coe,
    Subgroup.topologicalClosure_coe, ← hf.isClosedMap.closure_image_eq_of_continuous hf,
    ← MonoidHom.map_zpowers, Subgroup.coe_map]

omit [IsTopologicalGroup H] in
theorem isOpenMap (f : F →* H) (hf : Continuous f) (hs : Function.Surjective f) : IsOpenMap f :=
  (MonoidHom.isOpenQuotientMap_of_isQuotientMap (hf.isClosedMap.isQuotientMap hf hs)).isOpenMap

theorem exists_inl {k : ℕ} : ∀ b : GraphFlag k 0, ∃ h, .inl h = b
  | .inl h => ⟨h, rfl⟩
  | .inr i => i.elim0

abbrev stableGraph [T2Space F] {k g : ℕ} (G : CuspidalGraphOfGroups F k 0) (pos : 0 < k) (str : HasHyperbolicVertexGroups G (nl F))
    (count : G.Cnt g) (pres : PresAll G) (rigid : NoInclusionsBetweenVertexGroups G.D) : StableGraph F g where
  r := G.r
  k := k
  pos := pos
  vertex h := G.vx (.inl h)
  genus := G.gv
  sum_genus := count
  group := G.D
  isClosed v := (str.1 v).1
  loop h := G.yD (.inl h)
  surface v := by
    obtain ⟨closed, hyperbolic, ⟨rel, univ⟩, loops⟩ := str.1 v
    have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 closed.isCompact
    let e : {h // G.vx (.inl h) = v} ≃ {b // G.vx b = v} :=
      (Equiv.sumEmpty _ _).symm.subtypeEquiv fun _ => Iff.rfl
    refine ⟨G.nv v, (G.ev v).trans e.symm, G.α v, G.β v, G.z v, hyperbolic,
      ⟨rel, fun Q _ _ a b c h => ?_⟩, ?_⟩
    · simpa only [funext_iff, Function.comp_apply] using univ Q a b c h
    · have key := map_procyclicClosure ((G.D v).subtype.compLeft (Fin (G.nv v)))
        (continuous_pi fun j => continuous_subtype_val.comp (continuous_apply j))
      refine .trans ?_ ((key (yG G v)).symm.trans ((congrArg _ loops).trans (key (G.z v))))
      exact congrArg procyclicClosure <| funext fun j =>
        congrArg (fun b : {b // G.vx b = v} => G.y b.1) (e.apply_symm_apply (G.ev v j))
  path := G.t
  glue := str.2.1
  universal := pres
  rigid := rigid

end groups

theorem nonempty_algEquiv (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic L Ω] : Nonempty (AlgebraicClosure L ≃ₐ[L] Ω) :=
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  ⟨IsAlgClosure.equiv ..⟩

theorem continuous_of_isOpen {L A : Type} [Field L] [CharZero L] [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] (q : A →* GaloisGroup L) (h : ∀ z, IsOpen {y | q y z = z}) : Continuous q :=
  Weights.CurvePlace.continuous_of_isOpen_preimage _
    (fun z : AlgebraicClosure L => MulAction.stabilizer _ z) stabilizer_isOpen_of_isIntegral
    (fun _ h => AlgEquiv.ext h) h

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Extension K}

theorem exists_field [CharZero K] {A : Subgroup X.E} (ho : IsOpen (A : Set X.E)) (hn : A.Normal) :
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧ IsGalois K L ∧
      L.fixingSubgroup = A.map X.proj := by
  have h : IsOpen (A.map X.proj : Set (GaloisGroup K)) := isOpenMap _ X.continuous X.surjective _ ho
  have e : (IntermediateField.fixedField (A.map X.proj)).fixingSubgroup = A.map X.proj :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, Subgroup.isClosed_of_isOpen _ h⟩
  exact ⟨_, (InfiniteGalois.isOpen_iff_finite _).1 (by rw [e]; exact h),
    (InfiniteGalois.normal_iff_isGalois _).1 (by rw [e]; exact hn.map _ X.surjective), e⟩

theorem exists_projection [CharZero K] {A : Subgroup X.E} {L : IntermediateField K (AlgebraicClosure K)}
    (h : A.map X.proj = L.fixingSubgroup) (τ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure K) :
    ∃ q : A →* GaloisGroup L, Continuous q ∧ Function.Surjective q ∧
      ∀ y z, τ (q y z) = X.proj y (τ z) := by
  let e := ((MulEquiv.subgroupCongr h).trans L.fixingSubgroupEquiv).trans τ.symm.autCongr
  obtain ⟨q, hs, hq⟩ : ∃ q : A →* GaloisGroup L, Function.Surjective q ∧
      ∀ y z, τ (q y z) = X.proj y (τ z) :=
    ⟨e.toMonoidHom.comp (X.proj.subgroupMap A), e.surjective.comp (X.proj.subgroupMap_surjective A),
      fun y z => τ.apply_symm_apply _⟩
  refine ⟨q, continuous_of_isOpen q fun z => ?_, hs, hq⟩
  convert (stabilizer_isOpen_of_isIntegral (K := K) (τ z)).preimage
    (X.continuous.comp (continuous_subtype_val (p := (· ∈ A)))) using 1
  ext y
  change q y z = z ↔ X.proj y (τ z) = τ z
  rw [← hq, τ.injective.eq_iff]

variable [Algebra ℚ_[p] K] (c : Chart p X) {k g : ℕ} {G : CuspidalGraphOfGroups c.π.ker k 0}

theorem compactSpace_ker : CompactSpace c.π.ker :=
  isCompact_iff_compactSpace.1 (isClosed_singleton.preimage c.continuous).isCompact

theorem exists_curve [CharZero K] (model : CurveIffModel) (descends : CurveDescends p)
    (h : LeglessNodalConclusion p c.π g G) {L : IntermediateField K (AlgebraicClosure K)}
    (hL : L.fixingSubgroup = (E1 G).map X.proj) (v : Fin (G.r + 1)) :
    ∃ (Y : Extension L) (τ : AlgebraicClosure L ≃ₐ[L] AlgebraicClosure K) (j : Y.E →* X.E),
      Y.IsCurve ∧ Continuous j ∧ Function.Injective j ∧
      (∀ y z, τ (Y.proj y z) = X.proj (j y) (τ z)) ∧ Y.Δ.map j = (G.D v).map c.π.ker.subtype ∧
      Subgroup.map j '' Y.cuspGroups = {I | ∃ h, G.vx (.inl h) = v ∧ ∃ d ∈ G.D v,
        I = procyclicClosure ((d * G.y (.inl h) * d⁻¹ : c.π.ker) : X.E)} := by
  obtain ⟨-, str, -, -, -, -, -, isOpen, -, stabiliser, curve⟩ := h
  obtain ⟨image, kernel⟩ := stabiliser v
  have := compactSpace_ker c
  have : CompactSpace (G.D v) := isCompact_iff_compactSpace.1 (str.1 v).1.isCompact
  have : CompactSpace (VertexStabiliser₂ G v) := isCompact_iff_compactSpace.1 <|
    ((Subgroup.isClosed_of_isOpen _ isOpen).inter (isClosed_normalizer (D := (G.D v).map c.π.ker.subtype)
      ((str.1 v).1.isCompact.image continuous_subtype_val).isClosed)).isCompact
  obtain ⟨τ⟩ := nonempty_algEquiv L (AlgebraicClosure K)
  obtain ⟨q, hc, hs, hq⟩ := exists_projection (A := VertexStabiliser₂ G v) (by
    rw [hL, Subgroup.map_eq_map_iff]
    exact (congrArg (fun N => VertexStabiliser₂ G v ⊔ N = E1 G ⊔ N) c.ker).mp (Subgroup.map_eq_map_iff.1 image)) τ
  let Y : Extension L :=
    ⟨VertexStabiliser₂ G v, q, hc, hs, {I | ∃ i d, I = procyclicClosure (inc G v (d * yG G v i * d⁻¹))}⟩
  have matching : Matching p Y (inc G v) (prV G v) (yG G v) :=
    { θ := τ.toRingEquiv.trans c.θ.toRingEquiv
      j := .refl (VertexStabiliser₂ G v)
      isOpen := by
        rw [prj, MonoidHom.range_comp, MonoidHom.range_comp, Subgroup.range_subtype, image]
        exact c.isOpen.isOpenMap_subtype_val _ (isOpenMap _ c.continuous c.surjective _ isOpen)
      continuous_ι := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      injective := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun e : VertexStabiliser₂ G v => e.1) h))
      range := by
        refine le_antisymm ?_ fun e he => ?_
        · rintro _ ⟨d, rfl⟩
          exact Subtype.ext (congrArg (fun σ : c.Γ => σ.1) (MonoidHom.mem_ker.1 d.1.2))
        · obtain ⟨d, hd, h⟩ := kernel.le (x := e.1) ⟨e.2, MonoidHom.mem_ker.2 <| Subtype.ext
            (congrArg (fun σ : (prj c.π (VertexStabiliser₂ G v)).range => σ.1) (MonoidHom.mem_ker.1 he))⟩
          exact ⟨⟨d, hd⟩, Subtype.ext h⟩
      continuous_π := (continuous_subtype_val.comp (c.continuous.comp continuous_subtype_val)).subtype_mk _
      surjective := MonoidHom.rangeRestrict_surjective _
      apply := fun e z => (congrArg c.θ (hq e z)).trans (c.apply e (τ z))
      cuspGroups := rfl }
  refine ⟨Y, τ, (VertexStabiliser₂ G v).subtype, (model L Y).2 (descends L Y _ _ _ _ _ _ _ _ matching (curve v)),
    continuous_subtype_val, Subtype.val_injective, hq, ?_, ?_⟩
  · have : q.ker = c.π.ker.subgroupOf (VertexStabiliser₂ G v) := by
      refine .trans (Subgroup.ext fun y => ?_) (congrArg (·.subgroupOf (VertexStabiliser₂ G v)) c.ker.symm)
      change q y = 1 ↔ X.proj y = 1
      rw [AlgEquiv.ext_iff, AlgEquiv.ext_iff, τ.surjective.forall]
      exact forall_congr' fun z => by rw [← hq]; exact τ.injective.eq_iff.symm
    change q.ker.map (VertexStabiliser₂ G v).subtype = _
    rw [this, Subgroup.subgroupOf_map_subtype, inf_comm, kernel]
  · have key (i d) : (procyclicClosure (inc G v (d * yG G v i * d⁻¹))).map (VertexStabiliser₂ G v).subtype =
        procyclicClosure ((d.1 * G.y (G.ev v i).1 * d.1⁻¹ : c.π.ker) : X.E) :=
      map_procyclicClosure _ continuous_subtype_val _
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨i, d, rfl⟩, rfl⟩
      obtain ⟨h, e⟩ := exists_inl (G.ev v i).1
      exact ⟨h, e ▸ (G.ev v i).2, d, d.2, (key i d).trans (by rw [e])⟩
    · rintro _ ⟨h, hv, d, hd, rfl⟩
      exact ⟨_, ⟨(G.ev v).symm ⟨_, hv⟩, ⟨d, hd⟩, rfl⟩, (key _ _).trans (by rw [Equiv.apply_symm_apply])⟩

theorem isGraphOfCurves_of_eq {N : Subgroup X.E} [N.Normal] (h : N = X.Δ) (S : StableGraph N g)
    {L : IntermediateField K (AlgebraicClosure K)} (hS : S.IsOfCurves L) : X.IsGraphOfCurves g := by
  subst h
  exact ⟨S, L, hS⟩

end GraphOfNodal

open GraphOfNodal in
theorem isGraphOfCurves_of_nodal {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra ℚ_[p] K]
    {X : Extension K} (model : CurveIffModel) (descends : CurveDescends p) (c : Chart p X) {k g : ℕ}
    {G : CuspidalGraphOfGroups c.π.ker k 0} (h : LeglessNodalConclusion p c.π g G) : X.IsGraphOfCurves g := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have := compactSpace_ker c
  obtain ⟨pos, str, -, count, pres, rigid, perm, isOpen, normal, -⟩ := id h
  obtain ⟨L, finite, galois, hL⟩ := exists_field isOpen normal
  refine isGraphOfCurves_of_eq c.ker (stableGraph G pos str count pres rigid)
    ⟨finite, galois, fun e b => ?_, fun e => ?_, exists_curve c model descends h hL⟩
  · obtain ⟨b', f, vertex, edge⟩ := perm e (.inl b)
    obtain ⟨b', rfl⟩ := exists_inl b'
    exact ⟨b', _, inv_mem f.2, smul_eq_of_onto vertex, smul_eq_of_onto edge⟩
  · have hle : X.proj.ker ≤ E1 G := c.ker.ge.trans (le_iInf fun _ => le_sup_right)
    rw [hL, ← Subgroup.mem_comap, Subgroup.comap_map_eq_self hle, E1, Subgroup.mem_iInf,
      Function.Surjective.forall (exists_inl (k := k))]
    refine forall_congr' fun b => ?_
    rw [mem_sup_normal]
    exact exists_congr fun d => and_congr_right' <|
      (and_congr (mem_normalizer_map _ _) (mem_normalizer_map _ _)).symm

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Local

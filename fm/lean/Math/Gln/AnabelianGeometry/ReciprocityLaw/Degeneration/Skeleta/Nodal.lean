import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.LocalStatements
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.NodalFlags
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.NodalGluing
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Operations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open Filter Topology
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups GraphFlag E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (Nod prV)

namespace Nodal
variable {q : ℕ} {E G : Type} [Group E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem eventually_mem_iff [Fact q.Prime] {π : G →* LocalGalois q} {L : Type} {P H : Subgroup G}
    {C : L → Subgroup G} {m : ℤ} (S : Skeleton π P C m) (l : L) (hle : C l ≤ H)
    (hker : H ⊓ π.ker ≤ C l) : ∀ᶠ σ in 𝓝 1, ∀ e, π e = σ → (e ∈ H ↔ e ∈ C l) := by
  filter_upwards [(S.component _).lifts_flag ⟨.inr l, rfl⟩]
  rintro _ ⟨c, ⟨-, hc⟩, rfl⟩ e he
  replace hc : _ ∈ C l := inv_mem (mem_conjugate.1 hc)
  have ht : π (S.t (.inr l)) = 1 := S.le_ker (S.t _).2
  exact ⟨fun h => (mul_mem_cancel_right hc).1 (hker ⟨mul_mem h (hle hc), by simp [he, ht]⟩), (hle ·)⟩

variable [CompactSpace G] [TotallyDisconnectedSpace G]

theorem isPrimeTo_of_le {D P : Subgroup G} (hP : IsPrimeTo q P) (h : D ≤ P) : IsPrimeTo q D := by
  intro U hU hq
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 hU.isOpen
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO
    (hOU.ge (U.subgroupOf D).one_mem)
  refine hP (W.toSubgroup ⊓ P) ⟨inf_le_right, ?_⟩ (hq.trans ?_)
  · rw [Subgroup.inf_subgroupOf_right]
    exact W.isOpen.preimage continuous_subtype_val
  · have : U.relIndex D ∣ W.toSubgroup.relIndex D :=
      Subgroup.index_dvd_of_le fun d hd => hOU.le (hW hd)
    refine this.trans ?_
    rw [Subgroup.inf_relIndex_right, ← QuotientGroup.ker_mk' W.toSubgroup, Subgroup.relIndex_ker,
      Subgroup.relIndex_ker]
    exact Subgroup.card_dvd_of_le (Subgroup.map_mono h)

variable [Fact q.Prime] {Γ : Subgroup (LocalGalois q)} {r : E →* Γ} {f : E →* G}
  {π : G →* LocalGalois q}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem map_inf_ker (h : ∀ e, π (f e) = r e) (H : Subgroup E) :
    H.map f ⊓ π.ker = (H ⊓ r.ker).map f := by
  rw [show r.ker = π.ker.comap f by ext; simp [h]]
  exact SetLike.ext' (Set.image_inter_preimage f H π.ker).symm

variable [T2Space G] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E] [CompactSpace r.ker] {g n k : ℕ} {x : Fin n → r.ker} {𝒢 : CuspidalGraphOfGroups r.ker k n}

theorem nonempty_vertexSkeleton (hC : CurveSkeleton) (hq : g + 1 < q)
    (hΓ : IsOpen (Γ : Set (LocalGalois q))) (hr : Continuous r) (hs : Function.Surjective r)
    (h𝒢 : Nod q r x g 𝒢) (hf : Continuous f) (hπ : Continuous π) (hfr : ∀ e, π (f e) = r e)
    (hP : IsPrimeTo q (r.ker.map f)) (v) :
    Nonempty (Skeleton π (((𝒢.D v).map r.ker.subtype).map f)
      (fun b : {b // 𝒢.vx b = v} => (decomposition (𝒢.y b : E)).map f) (2 * 𝒢.gv v + 𝒢.nv v - 2)) := by
  obtain ⟨hstr, hconn, hcnt, hpres, -, -, hopen, -, hv, hcurve⟩ := h𝒢
  have hD := (hstr.1 v).1.isCompact
  have : CompactSpace (𝒢.D v) := isCompact_iff_compactSpace.1 hD
  have : CompactSpace (VertexStabiliser₂ 𝒢 v) := isCompact_iff_compactSpace.1 <| IsClosed.isCompact <|
    ((E1 𝒢).isClosed_of_isOpen hopen).inter
      (isClosed_normalizer (hD.image continuous_subtype_val).isClosed)
  have hrange : IsOpen ((prj r (VertexStabiliser₂ 𝒢 v)).range : Set (LocalGalois q)) := by
    rw [prj, MonoidHom.range_comp, MonoidHom.range_comp, Subgroup.range_subtype, (hv v).1]
    exact hΓ.isOpenMap_subtype_val _ <| (MonoidHom.isOpenQuotientMap_of_isQuotientMap
      (hr.isClosedMap.isQuotientMap hr hs)).isOpenMap _ hopen
  let j := (VertexStabiliser₂ 𝒢 v).subtype
  have hker : (prV 𝒢 v).ker = r.ker.comap j := Subgroup.ext fun e =>
    Subtype.ext_iff.trans (Subtype.ext_iff (a1 := r e) (a2 := 1)).symm
  have hmap : (prV 𝒢 v).ker.map j = (𝒢.D v).map r.ker.subtype := by
    rw [hker, Subgroup.map_comap_eq, Subgroup.range_subtype, (hv v).2]
  have hinc : (inc 𝒢 v).range = (prV 𝒢 v).ker := Subgroup.map_injective (VertexStabiliser₂ 𝒢 v).subtype_injective <| by
    rw [hmap, ← MonoidHom.range_comp]
    exact (r.ker.subtype.range_comp (𝒢.D v).subtype).trans (by rw [Subgroup.range_subtype])
  have hg := genus_le hconn hcnt v
  obtain ⟨C, hCy, ⟨S⟩⟩ := hC q _ _ _ G (inc 𝒢 v) (prV 𝒢 v) (f.comp j) π (𝒢.gv v) _ _ (by omega)
    (hstr.1 v).2.1 hrange (continuous_induced_rng.2 (hr.comp continuous_subtype_val).subtype_val)
    (MonoidHom.rangeRestrict_surjective _) (continuous_induced_rng.2 continuous_subtype_val.subtype_val)
    (fun _ _ h => Subtype.ext (Subtype.ext (congrArg j h))) hinc (hcurve v)
    (hf.comp continuous_subtype_val) hπ (fun e => hfr e) <| isPrimeTo_of_le hP <| by
      rw [← Subgroup.map_map, hmap]
      exact Subgroup.map_mono (Subgroup.map_subtype_le _)
  simp only [← Subgroup.map_map, hmap] at S
  have hinf (i) : (C i).map j ⊓ r.ker = Cyc (𝒢.y (𝒢.ev v i) : E) := by
    refine .trans ?_ ((congrArg _ (hCy i).2).trans (map_cyc (f := j) continuous_subtype_val _))
    rw [hker]
    exact SetLike.ext' (Set.image_inter_preimage j (C i) r.ker).symm
  have hgerm (i) := eventually_mem_iff S i (Subgroup.map_mono (le_decomposition (hinf i))) <| by
    rw [map_inf_ker hfr, decomposition_inf hstr hpres _ (.refl _), ← hinf]
    exact Subgroup.map_mono inf_le_left
  have h := skeletonCusps q G _ _ π _ _
    (fun b : {b // 𝒢.vx b = v} => (decomposition (𝒢.y b : E)).map f) _
    (𝒢.ev v).symm.toEmbedding hπ (fun i h => (h ((𝒢.ev v).symm.surjective i)).elim)
    (fun _ => hf.isClosedMap _ (isClosed_normalizer (Subgroup.isClosed_topologicalClosure _)))
    (fun b => ⟨1, one_mem _, by simpa using hgerm ((𝒢.ev v).symm b)⟩) S
  rwa [Nat.card_congr (𝒢.ev v), sub_add_cancel] at h

end Nodal

theorem nodalSkeleton_of (hC : CurveSkeleton) (hS : SkeletonStable) : NodalSkeleton := by
  intro q _ Γ E G _ _ _ _ _ _ _ _ _ _ _ _ r f π g n k _ _ x 𝒢 hq _ hΓ hr hs _ h𝒢 hf hπ hfr hP
  have hΔ : IsClosed (r.ker : Set E) := isClosed_singleton.preimage hr
  have : CompactSpace r.ker := isCompact_iff_compactSpace.1 hΔ.isCompact
  have hvertex := Nodal.nonempty_vertexSkeleton hC (by omega) hΓ hr hs h𝒢 hf hπ hfr hP
  obtain ⟨hstr, hconn, hcnt, hpres, -⟩ := h𝒢
  choose s hs using fun i => isConj_iff.1 (hstr.2.2 i).symm
  let t : GraphFlag k n → r.ker := Sum.elim (fun b => cond b.2 1 (𝒢.t b.1)⁻¹) s
  let N (y : r.ker) := (Nodal.decomposition (y : E)).map f
  let ρ := f.subgroupMap r.ker
  have hN (a y) : conjugate (ρ a : G) (N y) = N (a * y * a⁻¹) :=
    ((congrArg _ (Nodal.decomposition_conj a.1 y.1)).trans (CurveGroupOperations.map_conjugate f _ _)).symm
  have hflag (b) :
      conjugate (ρ (t b) : G) (Sum.elim (fun h => N (𝒢.c h.1)) (fun i => N (x i)) b) = N (𝒢.y b) := by
    rcases b with ⟨e, _ | _⟩ | i <;> refine (hN _ _).trans ?_
    · have h : N (𝒢.y (.inl (e, false)))⁻¹ = N (𝒢.y (.inl (e, false))) :=
        congrArg (Subgroup.map f) (Nodal.decomposition_inv _)
      simpa [t, CuspidalGraphOfGroups.c, eq_inv_of_mul_eq_one_right (hstr.2.1 e), mul_assoc] using h
    · simp [t, CuspidalGraphOfGroups.c]
    · exact congrArg N (hs i)
  rw [← Nodal.sum_euler hcnt]
  refine ⟨fun i => N (x i), (Nodal.exists_glued (D := fun v => ((𝒢.D v).map r.ker.subtype).map f) 𝒢.vx
    (fun e => N (𝒢.c e)) _ (fun b => ρ (t b)) (hf.isClosedMap _ hΔ) ?_
    (fun _ => Subgroup.map_mono (Subgroup.map_subtype_le _)) (fun v => ?_) ?_).imp
      fun S h => ⟨fun i => ?_, h.1, fun hk => h.2 ⟨0, hk⟩⟩⟩
  · rintro _ ⟨e, he, rfl⟩
    exact (hfr e).trans (congrArg Subtype.val he)
  · have := (hstr.1 v).2.1
    exact hS q G _ π _ _ _ hπ (by omega) (by simpa only [hflag] using (hvertex v).some)
  · intro φ hφ hD ht v w
    refine (f.subgroupMap_surjective r.ker).forall₂.2 (Nodal.connected hconn (fun v a => φ v (ρ a))
      (fun v => (hφ v).comp_continuous (continuous_induced_rng.2 (hf.comp continuous_subtype_val)))
      (fun v a d hd => ?_) (fun e a => ?_) v w)
    · rw [map_mul]
      exact hD v _ _ ⟨d, ⟨d, hd, rfl⟩, rfl⟩
    · simpa [t, CuspidalGraphOfGroups.vo, CuspidalGraphOfGroups.vt] using ht e (ρ a)
  · rw [Nodal.map_inf_ker hfr, Nodal.decomposition_inf hstr hpres _ (hstr.2.2 i), Nodal.map_cyc hf]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration

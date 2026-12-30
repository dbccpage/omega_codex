import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.BasesAndQuotients
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.OpenSubgroupType
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.CurveGroupType CategoryTheory
noncomputable section

def isFreeProfiniteOn {Ft : Type} [Group Ft] [TopologicalSpace Ft] {ι : Type} (e : ι → Ft) : Prop :=
  ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
    [TotallyDisconnectedSpace P] (v : ι → P), ∃! r : Ft →* P, Continuous r ∧ ∀ i : ι, r (e i) = v i

theorem exists_isFreeProfiniteOn (ι : Type) : ∃ (Ft : Type) (_ : Group Ft) (_ : TopologicalSpace Ft) (_ : IsTopologicalGroup Ft)
    (_ : CompactSpace Ft) (_ : T2Space Ft) (_ : TotallyDisconnectedSpace Ft) (e : ι → Ft), isFreeProfiniteOn e := by
  let G : GrpCat.{0} := GrpCat.of (FreeGroup ι)
  let η : FreeGroup ι →* ProfiniteGrp.ProfiniteCompletion.completion G := (ProfiniteGrp.ProfiniteCompletion.eta G).hom
  refine ⟨ProfiniteGrp.ProfiniteCompletion.completion G, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, fun i => η (FreeGroup.of i), fun P _ _ _ _ _ _ v => ?_⟩
  let f : G ⟶ GrpCat.of (ProfiniteGrp.of P) := GrpCat.ofHom (FreeGroup.lift v)
  have h1 : ∀ y : FreeGroup ι, (ProfiniteGrp.ProfiniteCompletion.lift f).hom.toMonoidHom (η y) = FreeGroup.lift v y :=
    fun y => ConcreteCategory.congr_hom (ProfiniteGrp.ProfiniteCompletion.lift_eta f) y
  have hc : Continuous (ProfiniteGrp.ProfiniteCompletion.lift f).hom.toMonoidHom :=
    (ProfiniteGrp.ProfiniteCompletion.lift f).hom.continuous_toFun
  refine ⟨(ProfiniteGrp.ProfiniteCompletion.lift f).hom.toMonoidHom, ⟨hc, fun i => (h1 _).trans (by simp)⟩, ?_⟩
  rintro r ⟨r1, r2⟩
  have h2 : r.comp η = FreeGroup.lift v := FreeGroup.ext_hom _ _ fun i => by simpa using r2 i
  refine MonoidHom.ext fun z => congrFun ((ProfiniteGrp.ProfiniteCompletion.denseRange (G := G)).equalizer r1 hc ?_) z
  funext y
  exact (DFunLike.congr_fun h2 y).trans (h1 y).symm

theorem rel_fin_one_eq_rel_mul {G : Type} [Group G] {g : ℕ} (a b : Fin g → G) (x : Fin 1 → G) :
    rel a b x = rel a b (Fin.elim0 : Fin 0 → G) * x 0 := by
  simp [rel]

section
variable {F : Type} [Group F] [TopologicalSpace F] {g n : ℕ}

theorem locallyConstant_hom_ext_marked_surface {α β : Fin g → F} {x : Fin n → F} (h : PreAll α β x) {P : Type} [Group P] [Finite P] (t1 t2 : F →* P)
    (h1 : IsLocallyConstant t1) (h2 : IsLocallyConstant t2) (ha : ∀ i, t1 (α i) = t2 (α i))
    (hb : ∀ i, t1 (β i) = t2 (β i)) (hx : ∀ c, t1 (x c) = t2 (x c)) : t1 = t2 :=
  (h.2 P _ _ _ (by rw [← ProLQuotients.gr_map_rel t2, h.1, map_one])).unique ⟨h1, ha, hb, hx⟩
    ⟨h2, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem one_cusp_presentation_of_isFreeProfiniteOn {a b : Fin g → F} (h : isFreeProfiniteOn (Sum.elim a b)) :
    PreAll a b fun _ : Fin 1 => (rel a b (Fin.elim0 : Fin 0 → F))⁻¹ := by
  refine ⟨by rw [rel_fin_one_eq_rel_mul, mul_inv_cancel], fun P _ _ a' b' ξ hξ => ?_⟩
  let _ : TopologicalSpace P := ⊥
  have : DiscreteTopology P := ⟨rfl⟩
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := h P (Sum.elim a' b')
  have ha : ∀ i, t (a i) = a' i := fun i => t2 (Sum.inl i)
  have hb : ∀ i, t (b i) = b' i := fun i => t2 (Sum.inr i)
  refine ⟨t, ⟨(IsLocallyConstant.iff_continuous _).2 t1, ha, hb, fun c => ?_⟩, ?_⟩
  · rw [rel_fin_one_eq_rel_mul] at hξ
    rw [map_inv, ProLQuotients.gr_map_rel, Subsingleton.elim c 0, eq_inv_of_mul_eq_one_right hξ]
    simp only [ha, hb]
    congr 2
    exact funext fun c => c.elim0
  · rintro t' ⟨s1, s2, s3, -⟩
    exact t3 t' ⟨s1.continuous, by rintro (i | i); exacts [s2 i, s3 i]⟩
end

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g n : ℕ}

theorem mem_closed_subgroup_of_generators_mem₂ {α β : Fin g → F} {x : Fin n → F} (h : PreAll α β x) (H : Subgroup F) (hH : IsClosed (H : Set F))
    (ha : ∀ i, α i ∈ H) (hb : ∀ i, β i ∈ H) (hx : ∀ c, x c ∈ H) (f : F) : f ∈ H := by
  by_contra hf
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (U := (fun u : F => f * u) ⁻¹' (H : Set F)ᶜ) (hH.isOpen_compl.preimage (by fun_prop)) (by simpa using hf)
  let π := QuotientGroup.mk' N.toSubgroup
  have : Finite (F ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have : DiscreteTopology (F ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
  have hπ : IsLocallyConstant π := (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  obtain ⟨t, ⟨t1, t2, t3, t4⟩, -⟩ := h.2 (H.map π) (fun i => ⟨π (α i), _, ha i, rfl⟩) (fun i => ⟨π (β i), _, hb i, rfl⟩)
    (fun i => ⟨π (x i), _, hx i, rfl⟩) (Subtype.ext (by
      refine (ProLQuotients.gr_map_rel (H.map π).subtype _ _ _).trans ?_
      refine (ProLQuotients.gr_map_rel π α β x).symm.trans ?_
      rw [h.1, map_one]; rfl))
  have e := locallyConstant_hom_ext_marked_surface h ((H.map π).subtype.comp t) π (t1.comp Subtype.val) hπ (fun i => congrArg Subtype.val (t2 i))
    (fun i => congrArg Subtype.val (t3 i)) (fun i => congrArg Subtype.val (t4 i))
  obtain ⟨y, y1, y2⟩ := (t f).2
  have e2 : π f = π y := (DFunLike.congr_fun e f).symm.trans y2.symm
  have := hN (QuotientGroup.eq.1 e2)
  simp only [Set.mem_preimage, mul_inv_cancel_left, Set.mem_compl_iff] at this
  exact this y1

theorem kill_cusps_of_map_generators {Ft : Type} [Group Ft] [TopologicalSpace Ft] [CompactSpace Ft] {a b : Fin g → Ft} {x : Fin n → Ft}
    {α β : Fin g → F} (ht : PreAll a b x) (h : PreAll α β (Fin.elim0 : Fin 0 → F)) (r : Ft →* F) (hr : Continuous r)
    (ha : ∀ i, r (a i) = α i) (hb : ∀ i, r (b i) = β i) (hx : ∀ c, r (x c) = 1) : Kill (Set.range x) r := by
  refine ⟨hr, fun f => ?_, by rintro _ ⟨c, rfl⟩; exact hx c, fun P _ _ t t1 t2 f hf => ?_⟩
  · exact mem_closed_subgroup_of_generators_mem₂ h r.range (isCompact_range hr).isClosed (fun i => ⟨_, ha i⟩) (fun i => ⟨_, hb i⟩) (·.elim0) f
  · have t3 : ∀ c, t (x c) = 1 := fun c => t2 _ ⟨c, rfl⟩
    obtain ⟨s, ⟨s1, s2, s3, -⟩, -⟩ := h.2 P (fun i => t (a i)) (fun i => t (b i)) Fin.elim0 (by
      have := congrArg t ht.1
      rw [ProLQuotients.gr_map_rel, map_one] at this
      simp only [t3] at this
      simpa [rel] using this)
    rw [locallyConstant_hom_ext_marked_surface ht t (s.comp r) t1 (s1.comp_continuous hr) (fun i => by simp [ha, s2]) (fun i => by simp [hb, s3])
      (fun c => by simp [hx, t3])]
    simp [hf]
end

end
end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.OpenSubgroupType

import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.QuotientTower

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal

theorem comap_topologicalClosure_closure_of_bijective {A B : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A] [Group B]
    [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B] (e : A →* B) (hc : Continuous e) (hb : Function.Bijective e)
    (S : Set B) : (Subgroup.closure S).topologicalClosure.comap e = (Subgroup.closure (e ⁻¹' S)).topologicalClosure := by
  have h1 : (Subgroup.closure S).comap e = Subgroup.closure (e ⁻¹' S) := by
    apply Subgroup.map_injective hb.1
    rw [Subgroup.map_comap_eq_self_of_surjective hb.2, MonoidHom.map_closure, Set.image_preimage_eq _ hb.2]
  rw [← h1]
  exact SetLike.coe_injective
    ((Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e hb) hc).preimage_closure (Subgroup.closure S : Set B))

theorem exists_place_comap_algEquiv {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] (j : K ≃ₐ[k] L) (O : Place k L) :
    ∃ P : Place k K, ∀ z, z ∈ P.1 ↔ j z ∈ O.1 := by
  refine ⟨⟨O.1.comap (j : K →+* L), fun c => ?_, fun e => O.2.2 (top_unique fun z _ => ?_)⟩, fun z => Iff.rfl⟩
  · show j _ ∈ O.1
    rw [j.commutes]; exact O.2.1 c
  · have : j.symm z ∈ O.1.comap (j : K →+* L) := by rw [e]; trivial
    have h2 : j (j.symm z) ∈ O.1 := this
    rwa [j.apply_symm_apply] at h2

variable (p : ℕ) {k G Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

theorem level_of_equivariant_iso {T : BranchedGaloisCover k G} {T1 : BranchedGaloisCover k Q} {V : Subgroup G} {W : Subgroup Q} [CompactSpace W] (e : W →* V) (hc : Continuous e)
    (hb : Function.Bijective e) (j : T1.KK ≃ₐ[k] T.KK) (hj : ∀ (w : W) z, j (T1.af w z) = T.af (e w) (j z))
    (h : Lev p T V) : Lev p T1 W := by
  obtain ⟨R, _, _, _, _, _, _, g, a, b, q, T2, i, h1, h2, h3, h4, ⟨h5, h6⟩, h7⟩ := h
  refine ⟨R, _, _, ‹_›, ‹_›, ‹_›, ‹_›, g, a, b, q.comp e, T2, (j.symm : T.KK →ₐ[k] T1.KK).comp i, h1, h2.comp hc,
    h3.comp hb.2, h4, ⟨fun w z => j.injective ?_, fun y => ?_⟩, ?_⟩
  · show j (j.symm (i (T2.af (q (e w)) z))) = j (T1.af w (j.symm (i z)))
    rw [hj, j.apply_symm_apply, j.apply_symm_apply, h5]
  · refine Iff.trans ⟨?_, ?_⟩ ((h6 (j y)).trans ⟨fun h w hw => j.injective ((hj w y).trans (h _ hw)), fun h v hv => ?_⟩)
    · rintro ⟨z, rfl⟩
      exact ⟨z, (j.apply_symm_apply _).symm⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, j.symm_apply_eq.2 hz⟩
    · obtain ⟨w, rfl⟩ := hb.2 v
      rw [← hj, h w hv]
  · rw [← MonoidHom.comap_ker, h7, comap_topologicalClosure_closure_of_bijective e hc hb]
    congr 2
    ext w
    constructor
    · rintro ⟨O, hO⟩
      obtain ⟨P, hP⟩ := exists_place_comap_algEquiv j O
      exact ⟨P, fun z => by rw [hP, hP, hj]; exact hO _⟩
    · rintro ⟨P, hP⟩
      obtain ⟨O, hO⟩ := exists_place_comap_algEquiv j.symm P
      refine ⟨O, fun y => ?_⟩
      obtain ⟨z, rfl⟩ := j.surjective y
      rw [← hj, hO, hO, j.symm_apply_apply, j.symm_apply_apply]
      exact hP z

theorem allOpenSubgroupTowerLevels_of (_F : InF) : allOpenSubgroupTowerLevels := by
  intro p _ k _ _ _ Q _ _ _ _ _ _ G _ _ _ _ _ _ T V q T1 i hV hc hb hq hC N hN
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  let u := MulEquiv.ofBijective q hb
  have hu : Continuous u.symm := (Continuous.homeoOfEquivCompactToT2 (f := u.toEquiv) hc).symm.continuous
  let r : Q →* G := V.subtype.comp u.symm.toMonoidHom
  have hr : Continuous r := continuous_subtype_val.comp hu
  have hrq : ∀ v : V, r (q v) = v := fun v => congrArg Subtype.val (u.symm_apply_apply v)
  have hi : Function.Bijective i := ⟨i.injective, fun y => (hq.2 y).2 fun v hv => by
    rw [show v = 1 from hb.1 (Eq.trans hv (map_one q).symm), Subgroup.coe_one, map_one]; rfl⟩
  obtain ⟨U, hU, ho, hn, hL⟩ := hC ((N.comap q).map V.subtype) (hV.isOpenMap_subtype_val _ (hN.preimage hc))
  have hW : IsOpen (U.comap r : Set Q) := ho.preimage hr
  have : CompactSpace (U.comap r) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hW).isCompact
  refine ⟨U.comap r, fun d hd => ?_, hW, hn.comap r, level_of_equivariant_iso p (r.subgroupComap U)
    ((hr.comp continuous_subtype_val).subtype_mk _) ⟨fun x y h => ?_, fun y => ?_⟩ (AlgEquiv.ofBijective i hi) (fun w z => ?_) hL⟩
  · obtain ⟨v, rfl⟩ := hb.2 d
    obtain ⟨w, hw, e⟩ := hU hd
    rw [hrq] at e
    exact (Subtype.ext e : w = v) ▸ hw
  · have h' : r x = r y := congrArg (fun t : U => (t : G)) h
    exact Subtype.ext (u.symm.injective (Subtype.ext h'))
  · obtain ⟨w, -, e⟩ := hU y.2
    have e' : r (q w) = y := (hrq w).trans e
    exact ⟨⟨q w, show r (q w) ∈ U from e' ▸ y.2⟩, Subtype.ext e'⟩
  · obtain ⟨d, hd⟩ := w
    obtain ⟨v, rfl⟩ := hb.2 d
    show i (T1.af (q v) z) = T.af (r (q v)) (i z)
    rw [hrq, hq.1]
end ProPGrothendieck

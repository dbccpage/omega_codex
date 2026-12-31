import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.DualBasis

noncomputable section
namespace ProPGrothendieck.SO.V
open Subgroup AbsoluteGrothendieck.SecondMomentDistributions Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.U (IsFreeProPQuotient)
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
omit [Fact p.Prime] in
theorem u.freeQuotient_bot_of_isQuotientMap {B : Type} [Group B] [TopologicalSpace B] (f : G →* B) (q : IsQuotientMap f) (h : IsFreeProPQuotient p f.ker) : IsFreeProPQuotient p (⊥ : Subgroup B) := by
  obtain ⟨n, x, h⟩ := h
  refine ⟨n, f ∘ x, fun P _ _ hP α => ?_⟩
  obtain ⟨t, ⟨t1, t2, t3⟩, tu⟩ := h P hP α
  obtain ⟨s, rfl⟩ : ∃ s : B →* P, s.comp f = t := ⟨f.liftOfSurjective q.surjective ⟨t, t2⟩, f.liftOfRightInverse_comp _ _ _⟩
  refine ⟨s, ⟨fun S => q.isOpen_preimage.1 (t1 S), bot_le, t3⟩, fun r ⟨r1, _, r3⟩ => (MonoidHom.cancel_right q.surjective).1 (tu _ ⟨r1.comp_continuous q.continuous, fun y m => ?_, r3⟩)⟩
  exact (congrArg r m).trans r.map_one
variable [IsTopologicalGroup G] {A : Type} {K W : Subgroup G}
theorem u.isLocallyConstant_of_ct (o : IsOpen (W : Set G)) {v : G → A} (h : IsRightInvariant₂ W v) : IsLocallyConstant v := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
  Filter.mem_of_superset ((o.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp)) fun y m => by simpa using h x _ m
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem u.apply_quotient_out_eq (l : K ≤ W) {v : G → A} (h : IsRightInvariant₂ W v) (g : G) : v (g : G ⧸ K).out = v g := by
  obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul K g
  rw [e, h g _ (l k.2)]
variable [K.Normal]
omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem u.ct_map_quotient_out (l : K ≤ W) {v : G → A} (h : IsRightInvariant₂ W v) : IsRightInvariant₂ (W.map (QuotientGroup.mk' K)) fun q => v q.out := by
  rintro g _ ⟨w, m, rfl⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  exact (u.apply_quotient_out_eq l h (g * w)).trans ((h g w m).trans (u.apply_quotient_out_eq l h g).symm)
omit [IsTopologicalGroup G] in
theorem u.exists_form_on_quotient_of_vanishes (l : K ≤ W) {m : G → ℂ_[p]} (h : IsZeroExtendedHom W m) (z : ∀ b ∈ K, m b = 0) : ∃ m', IsZeroExtendedHom (W.map (QuotientGroup.mk' K)) m' ∧ ∀ g : G, m' g = m g := by
  have c : IsRightInvariant₂ K m := fun g k o => by
    by_cases a : g ∈ W
    · rw [h.2.2 g a k (l o), z k o, add_zero]
    · rw [h.2.1 g a, h.2.1 _ fun b => a ((W.mul_mem_cancel_right (l o)).1 b)]
  have e := u.apply_quotient_out_eq le_rfl c
  refine ⟨fun q => m q.out, ⟨(QuotientGroup.isQuotientMap_mk K).continuous_iff.2 (h.1.congr fun g => (e g).symm), fun q n => h.2.1 _ fun o => n ⟨_, o, q.out_eq'⟩, ?_⟩, e⟩
  rintro _ ⟨a, r, rfl⟩ _ ⟨b, v, rfl⟩
  exact (e (a * b)).trans ((h.2.2 a r b v).trans (congrArg₂ _ (e a).symm (e b).symm))
theorem u.om_map_quotient_mk (l : K ≤ W) (o : IsOpen (W : Set G)) (h : ClassDyingOnMaximalSubgroups p W) : ClassDyingOnMaximalSubgroups p (W.map (QuotientGroup.mk' K)) := by
  obtain ⟨c, c1, c2, c3, c4, c5⟩ := h
  have o' : IsOpen (W.map (QuotientGroup.mk' K) : Set (G ⧸ K)) := QuotientGroup.isOpenMap_coe _ o
  have e : ∀ g h : G, c (g : G ⧸ K).out (h : G ⧸ K).out = c g h := fun g h => (congrFun (u.apply_quotient_out_eq l c2 g) _).trans (u.apply_quotient_out_eq l (c3 g) h)
  have d2 : IsRightInvariant₂ (W.map (QuotientGroup.mk' K)) fun a b : G ⧸ K => c a.out b.out := fun g w m => funext fun b => congrFun (u.ct_map_quotient_out l c2 g w m) b.out
  have d3 : ∀ a : G ⧸ K, IsRightInvariant₂ (W.map (QuotientGroup.mk' K)) fun b => c a.out b.out := fun a => u.ct_map_quotient_out l (c3 _)
  refine ⟨fun a b => c a.out b.out, ⟨isLocallyConstant_uncurry_of_apply (u.isLocallyConstant_of_ct o' d2) fun a => u.isLocallyConstant_of_ct o' (d3 a), fun a b d => ?_⟩, d2, d3, fun v h => c4 (fun g => v g) ?_, fun U a b => ?_⟩
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective d
    simp only [← QuotientGroup.mk_mul, e]
    exact c1.2 a b d
  · rw [isCoboundaryOn_top_iff] at h ⊢
    exact ⟨h.1.comp_continuous QuotientGroup.continuous_mk, fun a b => (e a b).symm.trans (h.2 a b)⟩
  obtain ⟨le, v, v1, v2⟩ := c5 (U.comap (QuotientGroup.mk' K)) (a.preimage QuotientGroup.continuous_mk) ((index_comap_of_surjective U (QuotientGroup.mk'_surjective K)).trans b)
  refine ⟨map_le_iff_le_comap.2 le, fun q => v q.out, u.ct_map_quotient_out l v1, (u.isLocallyConstant_of_ct o' (u.ct_map_quotient_out l v1)).comp_continuous continuous_subtype_val, fun g m h m' => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective h
  simp only [← QuotientGroup.mk_mul, e, u.apply_quotient_out_eq l v1]
  exact v2.2 g m h m'
theorem u.vf_of_ta_v0_v2_cu (ta : TA) (v0 : V0) (v2 : V2) (cu : ExponentPQuotientStatement) : U.ClassDiesInFreeQuotient := by
  classical
  intro p _ Y W V K l nW nV nK oV cK kv vw fq hW li hl
  have : MeasureValuedCocycles.Pf Y.Q := {}
  have := profinite_quo K cK
  have cπ : Continuous (QuotientGroup.mk' K) := QuotientGroup.continuous_mk
  have sπ := QuotientGroup.mk'_surjective K
  obtain ⟨pp, s, d⟩ := proP_finitelyGenerated_of_surjective (s := Finset.univ.image (Sum.elim Y.a Y.b)) (C.proP_surfaceGroup Y) (fun y => (topologicalClosure_coe ..).le (SurfaceGroupOuterActions.M.mk_dense (C.proP_surfaceGroup Y) Y.sf _ (isClosed_topologicalClosure _)
    (fun i => le_topologicalClosure _ (subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ i)))) y)) _ cπ sπ
  have oW := isOpen_mono vw oV
  have oF : IsOpen (V.map (QuotientGroup.mk' K) : Set (Y.Q ⧸ K)) := QuotientGroup.isOpenMap_coe _ oV
  have oW' : IsOpen (W.map (QuotientGroup.mk' K) : Set (Y.Q ⧸ K)) := QuotientGroup.isOpenMap_coe _ oW
  have : CompactSpace V := isCompact_iff_compactSpace.1 (isClosed_of_isOpen V oV).isCompact
  have fF : IsFreeProPQuotient p (⊥ : Subgroup (V.map (QuotientGroup.mk' K))) := by
    have c : Continuous ((QuotientGroup.mk' K).subgroupMap V) := (cπ.comp continuous_subtype_val).subtype_mk _
    refine u.freeQuotient_bot_of_isQuotientMap _ (c.isClosedMap.isQuotientMap c (MonoidHom.subgroupMap_surjective _ V)) ?_
    rwa [show ((QuotientGroup.mk' K).subgroupMap V).ker = K.subgroupOf V from Subgroup.ext fun y => Subtype.ext_iff.trans (QuotientGroup.eq_one_iff y.1)]
  obtain lz | ⟨x, x1, O, le, e, e0, oO, x2, x3⟩ := v0 p _ s pp d _ oF (nV.map _ sπ) fF _ (map_mono vw)
  · have r := v2 p _ s pp d _ oF (nV.map _ sπ) fF Y.odd _ (map_mono vw) (nW.map _ sπ) lz (u.om_map_quotient_mk (kv.trans vw) oW (cu p Y W hW))
    have := (ta p _ s pp d _ _ le_rfl oW' le_normalizer).1
    choose m m1 m2 using fun i => u.exists_form_on_quotient_of_vanishes (kv.trans vw) (hl i).1 (hl i).2
    have := (LinearIndependent.of_comp ((LinearMap.funLeft ℂ_[p] ℂ_[p] (QuotientGroup.mk' K)).comp (HomomorphismSpan p (W.map (QuotientGroup.mk' K))).subtype)
      (v := fun i => ⟨m i, Submodule.subset_span (m1 i)⟩) (by convert li using 1; exact funext fun i => funext (m2 i))).fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨x, rfl⟩ := sπ x
  have kO : K ≤ O.comap (QuotientGroup.mk' K) := (QuotientGroup.ker_mk' K).ge.trans (ker_le_comap _ _)
  refine ⟨x, fun m => x1 ⟨x, m, rfl⟩, O.comap (QuotientGroup.mk' K), (comap_mono le).trans (comap_map_eq_self ((QuotientGroup.ker_mk' K).le.trans kv)).le, e, e0, oO.preimage cπ, kO,
    by rwa [mem_comap, map_pow], fun m a b => ?_⟩
  obtain ⟨m', a', b'⟩ := u.exists_form_on_quotient_of_vanishes kO a b
  rw [map_comap_eq_self_of_surjective sπ] at a'
  exact (b' _).symm.trans (x3 m' a')
end ProPGrothendieck.SO.V

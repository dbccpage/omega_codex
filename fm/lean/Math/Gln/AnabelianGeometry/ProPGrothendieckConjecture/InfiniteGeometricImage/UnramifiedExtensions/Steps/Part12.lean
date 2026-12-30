import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.TwoLevelNodes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.OpenCentralizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleBaseCase

noncomputable section
namespace ProPGrothendieck.SO.W
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SO.M Filter Topology
theorem up_of (lu : LevelsCofinal₂) : FiniteOrbitOnDeepLevels := by
  intro p hp P Q E _ _ _ _ _ _ j o hP rf cj ij n G cG _ h
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j ij n
  have cκ := OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding cj ij hκ
  have kc := fun e => cκ.comp (Continuous.prodMk_right e)
  simp only [HasNoFiniteProcyclicOrbit, ← hκ, Subgroup.mem_map_iff_mem ij, not_forall, not_exists, not_and, not_not] at h
  obtain ⟨x, x1, t, U, h⟩ := h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := x)) (Ne.symm x1)
  refine ⟨N.toOpenSubgroup, fun l le cr => ?_⟩
  have := isCompact_iff_compactSpace.1 cG.isCompact
  have := l.O.toSubgroup.quotient_finite_of_isOpen cr.1
  have m := l.O.toSubgroup.pow_index_mem x
  obtain ⟨V, w⟩ := mk_op (α := κ.comp G.subtype) (cκ.comp (continuous_subtype_val.prodMap continuous_id)) x cr.1 (fun e => cr.2 _ (kc e))
    (mem_of_superset ((U.isOpen.preimage continuous_subtype_val).mem_nhds U.one_mem) fun e a => h e a e.2)
  obtain ⟨s, s1, s2⟩ := isOpen_induced_iff.1 V.isOpen
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one s1 (s2.ge V.one_mem)
  refine ⟨l.q ⟨_, m⟩, fun z => ?_, W.toOpenSubgroup, fun e a b d d1 => ?_⟩
  · let B := l.O.toSubgroup ⊔ .zpowers x
    obtain ⟨⟨Y, q, cq, -, k⟩, -⟩ := lu p P Q E j o hP rf cj ij n ⟨B, Subgroup.isOpen_mono le_sup_left cr.1⟩
    obtain ⟨r, hr⟩ := (t.eventually_mem (cr.1.mem_nhds l.O.one_mem)).exists
    let y : B := ⟨x, Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩
    have : Finite (B ⧸ l.O.toSubgroup.subgroupOf B) := AbsoluteGrothendieck.SurfaceGroupFreeCover.finite_quotient_subgroupOf_of_isOpen B _ cr.1
    have u : q (y ^ l.O.toSubgroup.index) ≠ 1 := fun z => hN (le ((k ⟨⟨l.O.toSubgroup.subgroupOf B, cr.1.preimage continuous_subtype_val⟩, inferInstance⟩).2 (IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun g => ⟨r, by
      obtain ⟨a, ha, _, ⟨i, rfl⟩, e⟩ := Subgroup.mem_sup_of_normal_left.1 g.2
      refine (QuotientGroup.eq_one_iff (g ^ p ^ r)).2 ((QuotientGroup.eq_one_iff (g.1 ^ p ^ r)).1 ?_)
      rw [← e, QuotientGroup.mk_pow, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff a).2 ha, one_mul, QuotientGroup.mk_zpow, ← zpow_natCast, zpow_comm, zpow_natCast, ← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).2 hr, one_zpow]⟩))
        (D.surfaceGroup_eq_one_of_pow_eq_one Subgroup.index_ne_zero_of_finite ((map_pow q y _).symm.trans z)))) rfl
    obtain ⟨T, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := q _)) u.symm
    obtain ⟨e, he⟩ := Y.pro T.toOpenSubgroup
    refine v (Subgroup.mem_sInf.1 (l.ker.le z) (T.toSubgroup.comap (q.comp (Subgroup.inclusion le_sup_left))) ⟨inferInstance, T.isOpen.preimage (cq.comp (continuous_subtype_val.subtype_mk _)), fun r a d => ?_, fun z a => ?_⟩) rfl
    · rw [Subgroup.index_comap] at d
      exact (Nat.prime_dvd_prime_iff_eq a hp.out).1 (a.dvd_of_dvd_pow (he ▸ d.trans (Subgroup.relIndex_dvd_index_of_normal _ _)))
    · rw [show z = 1 by simpa using a]; exact one_mem _
  obtain ⟨q, q1, q2⟩ := w ⟨e, b⟩ (s2.le (hW a))
  replace q2 := pow_mem_cyc_pow q2 l.O.toSubgroup.index
  rw [← map_pow, conj_pow] at q2
  refine ⟨l.q ⟨q, q1⟩, ?_⟩
  rw [← d1 _ ⟨_, cr.2 _ (kc e) _ m⟩ (hκ _ _), ← map_inv, ← map_mul, ← map_mul]
  refine mk_mp l.q l.con (self_mem_cyc₆ _) (IsInducing.subtypeVal.closure_eq_preimage_closure_image _ |>.ge (closure_mono ?_ q2))
  rintro _ ⟨k, rfl⟩
  exact ⟨_, ⟨k, rfl⟩, rfl⟩
end ProPGrothendieck.SO.W

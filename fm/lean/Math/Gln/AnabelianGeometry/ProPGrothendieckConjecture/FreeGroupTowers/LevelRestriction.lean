import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Ramification

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

example (p : ℕ) [Fact p.Prime] (k G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (r : ℕ) :
    (∀ (T : BranchedGaloisCover k G) (D : OpenSubgroup G) (_ : k →+* Qb p), Fr p G r →
      (∀ (T1 : BranchedGaloisCover k D.toSubgroup) (e : T.KK ≃ₐ[k] T1.KK), (∀ z v hv, e (T.af v z) = T1.af ⟨v, hv⟩ (e z)) →
        (Max T1 (D.toSubgroup.index * (r - 1) + 1) ↔ Max T r)) ∧
      ∃ (T1 : BranchedGaloisCover k D.toSubgroup) (e : T.KK ≃ₐ[k] T1.KK), ∀ z v hv, e (T.af v z) = T1.af ⟨v, hv⟩ (e z)) ↔ FreeTowerRestrictionToOpen p k G r := by
  have a : ∀ (D : Subgroup G) (T : BranchedGaloisCover k G) (T1 : BranchedGaloisCover k D) (e : T1.KK ≃ₐ[k] T.KK), (∀ (v : D) z, e (T1.af v z) = T.af v (e z)) ↔
      ∀ z v hv, e.symm (T.af v z) = T1.af ⟨v, hv⟩ (e.symm z) := fun D T T1 e =>
    ⟨fun h z v hv => e.injective (by rw [h, e.apply_symm_apply, e.apply_symm_apply]),
      fun h v z => e.symm.injective (by rw [h _ _ v.2, e.symm_apply_apply, e.symm_apply_apply])⟩
  constructor
  · rintro h hF ⟨ι⟩ D T hD
    obtain ⟨x, T1, e, y⟩ := h T ⟨D, hD⟩ ι hF
    exact ⟨⟨T1, e.symm, (a D T T1 e.symm).2 y⟩, fun T1 e he => (x T1 e.symm ((a D T T1 e).1 he)).symm⟩
  · intro h T D ι hF
    obtain ⟨⟨T1, e, y⟩, x⟩ := h hF ⟨ι⟩ D.toSubgroup T D.isOpen
    exact ⟨fun T1 e he => (x T1 e.symm ((a _ T T1 e.symm).2 he)).symm, T1, e.symm, (a _ T T1 e).1 y⟩

theorem schreierRank_subgroupOf {G : Type} [Group G] {D V : Subgroup G} (h : V ≤ D) (r : ℕ) : rk (V.subgroupOf D) (rk D r) = rk V r := by
  simp only [rk, Nat.add_sub_cancel]
  rw [← mul_assoc, ← Subgroup.relIndex_mul_index h]
  rfl

theorem gn_subgroupOf_iff {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {D V : Subgroup G} [CompactSpace D] (h : V ≤ D) (T : BranchedGaloisCover k G) (T1 : BranchedGaloisCover k D)
    (e : T1.KK ≃ₐ[k] T.KK) (he : ∀ (v : D) z, e (T1.af v z) = T.af v (e z)) (n : ℕ) :
    IsFunctionFieldOfGenus k (fx k T1.af (V.subgroupOf D)) n ↔ IsFunctionFieldOfGenus k (fx k T.af V) n := by
  have hr : (fx k T1.af (V.subgroupOf D)).map e.toAlgHom = fx k T.af V := by
    ext z
    obtain ⟨z, rfl⟩ := e.surjective z
    rw [(ga_holds₂ k G T).1]
    refine ⟨?_, fun q => ⟨z, ((ga_holds₂ k D T1).1 _ _).2 fun d hd => e.injective ((he d z).trans (q _ hd)), rfl⟩⟩
    rintro ⟨y, hy, q⟩ d hd
    obtain rfl : y = z := e.injective q
    exact (he ⟨d, h hd⟩ y).symm.trans (congrArg e (((ga_holds₂ k D T1).1 _ _).1 hy ⟨d, h hd⟩ hd))
  let E := ((fx k T1.af (V.subgroupOf D)).equivMap e.toAlgHom).trans (IntermediateField.equivOfEq hr)
  exact ⟨fun q => ((gn_holds₂ k _ _ _ q).1 (RingEquiv.refl k) E.toRingEquiv (fun c => E.commutes c) n).2 rfl,
    fun q => ((gn_holds₂ k _ _ _ q).1 (RingEquiv.refl k) E.symm.toRingEquiv (fun c => E.symm.commutes c) n).2 rfl⟩

theorem allTowerRestriction_of_schreier (hSCH : allFreeProPSchreier) (hISO : allFreeTowerIsomorphism) : allTowerRestriction := by
  intro p _ k _ _ _ G _ _ _ _ _ _ r hF hι D T hD
  have : CompactSpace D := isCompact_iff_compactSpace.1 (D.isClosed_of_isOpen hD).isCompact
  have hFD := (hSCH p G r hF).2.2 D hD
  refine ⟨?_, fun T1 e he => ⟨fun hM => allRamificationBound_of_schreier hSCH hISO p k D _ hFD hι T1 fun N hN => ?_,
    fun hM => allRamificationBound_of_schreier hSCH hISO p k G r hF hι T fun N hN => ?_⟩⟩
  · obtain ⟨T1, i, h1, h2⟩ := allQuotientTowerExists_holds k D G T D (MonoidHom.id D) hD continuous_id Function.surjective_id
    exact ⟨T1, AlgEquiv.ofBijective i ⟨i.toRingHom.injective, fun y => (h2 y).2 fun v hv => by
      obtain rfl : v = 1 := hv
      simp⟩, h1⟩
  · obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := Subtype.val '' (N : Set D))
      (hD.isOpenMap_subtype_val _ hN) ⟨1, N.one_mem, rfl⟩
    have hVD : V.toSubgroup ≤ D := fun v hv => by
      obtain ⟨w, -, rfl⟩ := hV hv
      exact w.2
    obtain ⟨n, a, b⟩ := allTowerLowerBound_holds p k G r hF T hM V.toSubgroup V.isOpen
    refine ⟨V.toSubgroup.subgroupOf D, fun v hv => ?_, V.isOpen.preimage continuous_subtype_val, inferInstance, n, ?_,
      (gn_subgroupOf_iff hVD T T1 e he n).2 b⟩
    · obtain ⟨w, hw, q⟩ := hV hv
      exact Subtype.ext q ▸ hw
    · rw [schreierRank_subgroupOf hVD]
      omega
  · obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (N : Set G) ∩ D)
      (hN.inter hD) ⟨N.one_mem, D.one_mem⟩
    have hVD : V.toSubgroup ≤ D := fun v hv => (hV hv).2
    obtain ⟨n, a, b⟩ := allTowerLowerBound_holds p k D _ hFD T1 hM (V.toSubgroup.subgroupOf D) (V.isOpen.preimage continuous_subtype_val)
    rw [schreierRank_subgroupOf hVD] at a
    exact ⟨V.toSubgroup, fun v hv => (hV hv).1, V.isOpen, inferInstance, n, by omega, (gn_subgroupOf_iff hVD T T1 e he n).1 b⟩
end ProPGrothendieck.FreeGroupTowers

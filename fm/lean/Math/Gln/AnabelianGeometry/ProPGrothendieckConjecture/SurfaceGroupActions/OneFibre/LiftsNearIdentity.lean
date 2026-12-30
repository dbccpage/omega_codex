import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoveringInertiaStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedFieldAction

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open Filter Topology IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C AbsoluteGrothendieck
theorem eventually_lift_of_action_fixes {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (T : BranchedGaloisCover (Qb p) Y.Q) (hT : T.IsFreeOnPlacesWithGenus Y.g) (z : T.KK) :
    ∀ᶠ e in 𝓝 (1 : Z.E), ∀ τ, T.LiesOverWithActionFixing (Z.pr e) τ (Z.κ e) ∅ → τ z = z := by
  let N : OpenSubgroup Y.Q := ⟨(MulAction.stabilizer (RingAut T.KK) z).comap T.af, T.lin.2 z⟩
  have hN : z ∈ fx _ T.af N := (tower_mem_fixedField_iff T _ _).2 fun d hd => hd
  obtain ⟨N', hN'⟩ := allTowerLevelOne_holds p (Qb p) Y.Q _ _ (sg_tp_generators Y) ⟨RingHom.id _⟩ T hT N
  obtain ⟨M, hM⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one (N ⊓ N').isClopen (N ⊓ N').one_mem
  have hz : z ∈ fx _ T.af M.toSubgroup := (tower_mem_fixedField_iff T _ _).2 fun d hd => (hM hd).1
  obtain ⟨s, hs⟩ := act_lev allTowerSecondProperty_holds T M ⟨z, hz⟩
  have h1 : ∀ᶠ e in 𝓝 (1 : Z.E), ∀ x ∈ s, Z.pr e x = x := (eventually_all_finset s).2 fun x _ =>
    ((stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) x).preimage Z.con.2.2).mem_nhds (by simp)
  filter_upwards [h1, act_cen Z.j Z.κ Z.con.1 Z.con.2.1 (fun e q => (Z.inn e q).1) M.toSubgroup M.isOpen] with e he hc τ hτ
  obtain ⟨θ, hθ, hθz⟩ := hs (Z.pr e).toRingEquiv he
  have h2 : ∀ d, Z.κ e d ∈ M.toSubgroup ↔ d ∈ M.toSubgroup := fun d =>
    ⟨fun h => by simpa using M.toSubgroup.mul_mem h (hc d), fun h => by simpa using M.toSubgroup.mul_mem h (M.toSubgroup.inv_mem (hc d))⟩
  obtain ⟨t, ht⟩ := exists_ringAut_restrict_of_range_stable (fx _ T.af M.toSubgroup).val.toRingHom τ fun w => by
    have : ∀ w, w ∈ Set.range (fx (Qb p) T.af M.toSubgroup).val.toRingHom ↔ w ∈ fx (Qb p) T.af M.toSubgroup :=
      fun w => ⟨fun ⟨y, h⟩ => h ▸ y.2, fun h => ⟨⟨w, h⟩, rfl⟩⟩
    rw [this, this, tower_mem_fixedField_iff, tower_mem_fixedField_iff]
    refine ⟨fun h d hd => τ.injective (by rw [hτ.2.1, h _ ((h2 d).2 hd)]), fun h d hd => ?_⟩
    obtain ⟨d, rfl⟩ := (Z.κ e).surjective d
    rw [← hτ.2.1, h _ ((h2 d).1 hd)]
  replace ht : ∀ y, (t y).1 = τ y.1 := ht
  have h3 := hN' M (fun d hd => (hM hd).2) (θ.trans t.symm) ⟨fun c => t.symm_apply_eq.2 (Subtype.ext (by
      rw [ht]; exact (congrArg Subtype.val (hθ.1 c)).trans (hτ.1 c).symm)), fun q y y' hy => τ.injective (by
      have e1 := (tower_mem_fixedField_iff T _ _).1 (θ y).2 _ (hc q)
      show τ (t.symm (θ y')).1 = τ (T.af q (t.symm (θ y)).1)
      rw [hτ.2.1, ← ht, ← ht, t.apply_symm_apply, t.apply_symm_apply, hθ.2 q y y' hy]
      conv_rhs => rw [← e1, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
      rfl)⟩ ⟨z, hz⟩ hN
  have h4 : t ⟨z, hz⟩ = ⟨z, hz⟩ := (hθz.symm.trans (t.symm_apply_eq.1 h3)).symm
  exact (ht _).symm.trans (congrArg Subtype.val h4)
theorem acts_on_tower_of_lifts_near_one {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (A : Subgroup Z.E) (T : BranchedGaloisCover (Qb p) Y.Q) (hT : T.IsFreeOnPlacesWithGenus Y.g)
    (h : Z.HoldsNearOne A fun e => ∃ τ, T.LiesOverWithActionFixing (Z.pr e) τ (Z.κ e) ∅) : Z.ActsOnTowerNearOne A T := by
  obtain ⟨U, hU⟩ := h
  refine ⟨hT, fun B => ?_⟩
  obtain ⟨V, h1, h2, h3⟩ := eventually_nhds_iff.1 ((eventually_all_finset B).2 fun z _ => eventually_lift_of_action_fixes Z T hT z)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one h2 h3
  refine ⟨U ⊓ N.toOpenSubgroup, fun e he hn => ?_⟩
  obtain ⟨τ, hτ⟩ := hU e he hn.1
  exact ⟨τ, hτ.1, hτ.2.1, fun z hz => h1 e (hN hn.2) z hz τ hτ⟩
theorem generatedTower_holds : GeneratedTowerStatement := fun _ _ _ Z A _ T _ hT _ ⟨U, hU⟩ =>
  acts_on_tower_of_lifts_near_one Z A T hT ⟨U, fun e he hu => (hU e he hu).imp fun _ h => ⟨h.1, h.2.1, by simp⟩⟩
end ProPGrothendieck.OpenSubgroupCriterionThirdCase

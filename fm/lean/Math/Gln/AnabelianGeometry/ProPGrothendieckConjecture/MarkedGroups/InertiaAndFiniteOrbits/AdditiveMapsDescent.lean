import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.OpenSubgroupPresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.LocalConverse
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SurfaceGroupOuterActions.K (HasWeightsZeroOneAlong)
open ProPGrothendieck.SenTheoryCharts (Qb)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
open AbsoluteGrothendieck.LevelTreeComparison (Op cj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up)
variable {p : ℕ} [Fact p.Prime] {Q G : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
theorem sl_cnt {g n : ℕ} {a b : Fin g → Q} {x : Fin n → Q} (h : ProfiniteSurfaceGroupLocal.PreAll a b x) : {N : Subgroup Q | IsOpenCharacteristicSubgroup N}.Countable := by
  refine (Set.countable_iUnion fun k : ℕ => ((Set.Finite.of_injOn (f := fun t : Q →* Equiv.Perm (Fin k) => (t ∘ a, t ∘ b, t ∘ x)) (s := {t | IsLocallyConstant t}) (Set.mapsTo_univ _ _)
    (fun s hs t ht e => ?_) Set.finite_univ).image MonoidHom.ker).countable).mono fun N ⟨o, c⟩ => ?_
  · simp only [Prod.ext_iff] at e
    exact (h.2 _ (t ∘ a) (t ∘ b) (t ∘ x) ((CurveSurfaceGroup.as_rel_map t a b x).symm.trans (by rw [h.1, map_one]))).unique ⟨hs, congrFun e.1, congrFun e.2.1, congrFun e.2.2⟩
      ⟨ht, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  · have : N.Normal := ⟨fun u m s => c (MulAut.conj s) (continuous_mulAut_conj₅ s) u m⟩
    have := N.quotient_finite_of_isOpen o
    have := QuotientGroup.discreteTopology o
    let t := (Finite.equivFin (Q ⧸ N)).permCongrHom.toMonoidHom.comp (MulAction.toPermHom (Q ⧸ N) (Q ⧸ N))
    have i : Function.Injective t := fun _ _ e => MulAction.toPerm_injective ((Finite.equivFin (Q ⧸ N)).permCongrHom.injective e)
    exact Set.mem_iUnion.2 ⟨_, t.comp (QuotientGroup.mk' N), ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk).comp t,
      by rw [← MonoidHom.comap_ker, t.ker_eq_bot_iff.2 i, MonoidHom.comap_bot, QuotientGroup.ker_mk']⟩
theorem sl_kill {O : Subgroup Q} (o : IsOpen (O : Set Q)) {ψ : O → ℂ_[p]} (c : Continuous ψ) (h : ∀ u v, ψ (u * v) = ψ u + ψ v) (u : O) (m : u.1 ∈ Op p O) : ψ u = 0 := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen o).isCompact
  let f : O →* Multiplicative ℂ_[p] := .mk' (fun x => .ofAdd (ψ x)) h
  refine norm_le_zero_iff.1 (le_of_forall_gt fun ε e => ?_)
  let V := ((IsUltrametricDist.ball_openAddSubgroup ℂ_[p] e).toAddSubgroup.toSubgroup).comap f
  have mV : ∀ v, v ∈ V ↔ ‖ψ v‖ < ε := fun v => mem_ball_zero_iff
  have oV : IsOpen (V : Set O) := Metric.isOpen_ball.preimage c
  have := V.quotient_finite_of_isOpen oV
  refine (mV u).1 ((mem_pResidual_iff u).1 m V inferInstance oV (IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun v => ?_)))
  have l : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (zC p), ProPGrothendieck.SenTheoryCharts.norm_zC₂, PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨k, hk⟩ := ((((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) l).mul_const ‖ψ v‖).eventually_lt_const (by simpa using e))).exists
  refine ⟨k, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mV, show ψ (v ^ p ^ k) = (p ^ k) • ψ v from congrArg Multiplicative.toAdd (f.map_pow v _)]
  simpa using hk
variable [T2Space Q] [TotallyDisconnectedSpace Q] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {N : Subgroup Q} {q : N →* G}
theorem sl_fac (o : IsOpen (N : Set Q)) (hq : Up p N q) (A : OpenSubgroup G) : ∃ (O : OpenSubgroup Q) (t : O →* A) (s : A → O), O.toSubgroup ≤ N ∧ Continuous t ∧ (∀ a, t (s a) = a) ∧
    (∀ u : N, u.1 ∈ O ↔ q u ∈ A) ∧ (∀ (u : O) (v : N), u.1 = v.1 → (t u).1 = q v) ∧ ∀ ψ : O → ℂ_[p], Continuous ψ → (∀ u v, ψ (u * v) = ψ u + ψ v) →
      Continuous (ψ ∘ s) ∧ (∀ u v, ψ (s (u * v)) = ψ (s u) + ψ (s v)) ∧ ∀ u, ψ (s (t u)) = ψ u := by
  obtain ⟨_, _, pr⟩ := maxProPQuotient_proP o hq
  have op : ∀ B : Subgroup G, IsOpen (B : Set G) → IsOpen (((B.comap q).map N.subtype : Subgroup Q) : Set Q) := fun B b => o.isOpenMap_subtype_val _ (b.preimage hq.1)
  let O : OpenSubgroup Q := ⟨(A.toSubgroup.comap q).map N.subtype, op _ A.isOpen⟩
  have le : O.toSubgroup ≤ N := Subgroup.map_subtype_le _
  have mO : ∀ u : N, u.1 ∈ O ↔ q u ∈ A := fun u => Subgroup.mem_map_iff_mem N.subtype_injective
  let t : O →* A := (q.comp (Subgroup.inclusion le)).codRestrict A fun u => (mO ⟨u.1, le u.2⟩).1 u.2
  have tc : Continuous t := (hq.1.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have ts : Function.Surjective t := fun a => let ⟨u, e⟩ := hq.2.1 a.1; ⟨⟨u.1, (mO u).2 (e ▸ a.2)⟩, Subtype.ext e⟩
  obtain ⟨s, hs⟩ := ts.hasRightInverse
  have : CompactSpace O := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  obtain ⟨B, b⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one A.isOpen A.one_mem
  have := B.toSubgroup.quotient_finite_of_isOpen B.isOpen
  obtain ⟨k, hk⟩ : ∃ k, B.toSubgroup.index = p ^ k := exists_index_openSubgroup_eq_pow_of_proP Fact.out pr B.toOpenSubgroup
  have e1 : ((B.toSubgroup.comap q).map N.subtype).subgroupOf N = B.toSubgroup.comap q := Subgroup.comap_map_eq_self_of_injective N.subtype_injective _
  have e2 : Op p N ≤ Op p O.toSubgroup := (pResidual_eq_of_relIndex_pow (Subgroup.map_subtype_le _) (op _ B.isOpen) (e1.symm ▸ inferInstance) (a := k)
    (by rw [Subgroup.relIndex, e1, Subgroup.index_comap_of_surjective _ hq.2.1, hk])).le.trans (pResidual_mono (Subgroup.map_mono (Subgroup.comap_mono b)))
  refine ⟨O, t, s, le, tc, hs, mO, fun u v e => congrArg q (Subtype.ext e), fun ψ c h => ?_⟩
  obtain ⟨f, fc, hf⟩ := CurveSurfaceGroup.as_lift t (MonoidHom.mk' (fun x => Multiplicative.ofAdd (ψ x)) h) tc ts (continuous_ofAdd.comp c) fun u e =>
    sl_kill (O := O.toSubgroup) O.isOpen c h u (e2 ((maxProPQuotient_eq_one_iff_mem_pResidual hq ⟨u.1, le u.2⟩).1 (congrArg Subtype.val e)))
  have e : ∀ a, ψ (s a) = (f a).toAdd := fun a => congrArg Multiplicative.toAdd ((hf _).symm.trans (congrArg f (hs a)))
  exact ⟨(continuous_toAdd.comp fc).congr fun a => (e a).symm, fun u v => by simp [e], fun u => (e _).trans (congrArg Multiplicative.toAdd (hf u))⟩
end ProPGrothendieck.MarkedSurfaceGroups

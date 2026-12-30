import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.UnramifiedMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CurveStructures.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Homomorphisms.HomomorphismSpace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.FixedPlaces

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open scoped Pointwise
theorem existsUnramifiedContinuousMap_holds : ExistsUnramifiedContinuousMap := by
  classical
  intro p _ X hp M C Q _ _ _ _ k ⟨⟨⟨S, hS⟩, hd, _, ha, hC⟩, c, o, e⟩
  obtain ⟨q1, q2, -⟩ := compact_totallyDisconnected_proP_of_qt M (C := C) (p := p) (h := k) ⟨c, o, e.ge, e ▸ normal_map_Nu ..⟩
  obtain ⟨t, ht⟩ := (trdeg_ne_zero_iff.1 (by rw [hd]; exact one_ne_zero) : Algebra.Transcendental (Qb p) M).transcendental
  have ht' : Transcendental (Qb p) t.1 := fun a => ht (isAlgebraic_iff.2 a)
  have fx : ∀ s ∈ X.PointwiseFixingSubgroup X.ConstantField₃, (∀ f ∈ S, s f = f) → s ∈ X.PointwiseFixingSubgroup M := fun s a b => mem_Fx_iff_forall_apply_eq.2 fun z m => by
    rw [← hS] at m
    induction m using adjoin_induction with
    | mem z m => exact b z m
    | algebraMap z => exact mem_Fx_iff_forall_apply_eq.1 a _ ⟨z, rfl⟩
    | add _ _ _ _ u v => rw [map_add, u, v]
    | inv _ _ u => rw [map_inv₀, u]
    | mul _ _ _ _ u v => rw [map_mul, u, v]
  have gm : AutomorphismCondition X (· ∈ X.PointwiseFixingSubgroup M) := ⟨S, S.finite_toSet, fun s a => fx s (Fx_le_Fx_of_subset Set.subset_union_right a) fun f b => mem_Fx_iff_forall_apply_eq.1 a f (.inl b)⟩
  have ev := (((eventually_all_finset S).2 fun f _ => eventually_cofinite_stabilizer_fixes₂ ev_holds₂ hp ht' f).and ((eventually_all_finite hC).2 fun d _ => eventually_cofinite_comap_ne t.2 d)).and (eventually_cofinite_ne 0)
  let ψ : X.PointwiseFixingSubgroup M ≃* ProPGrothendieck.Ge M := (algEquivMulEquivFixing X M).symm.trans (geometricGroupEquiv₂ M)
  obtain ⟨r, hr⟩ : ∃ r : X.Au → Q, ∀ s m, r s = k (ψ ⟨s, m⟩) := ⟨fun s => if m : s ∈ X.PointwiseFixingSubgroup M then k (ψ ⟨s, m⟩) else 1, fun s m => dif_pos m⟩
  refine ⟨q1, q2, t, _, r, ⟨⟨ht', ev, Fx_le_Fx_of_subset fun _ ⟨z, a⟩ => a ▸ M.algebraMap_mem z, rfl, fun _ _ _ _ => (mul_one _).symm,
    fun _ _ => gm.imp fun _ a => ⟨a.1, fun s m => ⟨a.2 s m, nofun⟩⟩, fun V v s a b => ⟨fx s (Fx_le_Fx_of_subset (Set.subset_insert _ _) a) fun f l => (not_not.1 v.2.2).1.1 f l V ⟨v.1, v.2.1, rfl⟩ s a b, rfl⟩⟩,
    Fx_le_Fx_of_subset (Set.singleton_subset_iff.2 t.2), ⟨0, fun a => a.2 rfl⟩, fun s a s' a' => ?_, fun N => ?_, fun V v s m b => ?_⟩, fun s m => ⟨ψ ⟨s, m⟩, fun _ => rfl, (hr s m).symm⟩⟩
  · rw [hr s a, hr s' a', hr _ (mul_mem a a'), ← map_mul, ← map_mul]; rfl
  · obtain ⟨T, hT⟩ := (mem_nhds_one_galois_iff_exists_finset {γ | k (geometricGroupEquiv₂ M γ) ∈ N}).1 ((N.isOpen.preimage (c.comp (continuous_geometricGroupEquiv M))).mem_nhds (by simp))
    refine gm_imp (gm_and_homomorphismSpace gm (Q := (· ∈ X.PointwiseFixingSubgroup T)) ⟨T, T.finite_toSet, fun s => (Fx_le_Fx_of_subset Set.subset_union_left ·)⟩) fun s m => ?_
    rw [hr s m.1]
    exact hT ((algEquivMulEquivFixing X M).symm ⟨s, m.1⟩) (mem_Fx_iff_forall_apply_eq.1 m.2)
  · have : ψ ⟨s, m⟩ ∈ k.ker := e ▸ Subgroup.mem_sInf.2 fun N hN => hN.2.2.2 V (Pl_Qb_iff_Pl_padic.2 v.1) (fun h => (not_not.1 v.2.2).1.2 _ h V ⟨v.1, v.2.1, rfl⟩ rfl) _
      ((inertia_iff_decomposition v.1 _).2 fun z => (smul_valuationSubring_eq_iff₂.1 b z).symm)
    exact (hr s m).trans this
end ProPGrothendieck.HyperbolicCurves

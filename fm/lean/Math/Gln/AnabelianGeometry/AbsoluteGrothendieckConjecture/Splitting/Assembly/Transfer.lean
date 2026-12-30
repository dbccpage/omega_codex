import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainComplexLemmas.Basic

namespace AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] {ρ : H0 →* MulAut F} {W : Subgroup F} (L : UniformWeightSurfaceGroups.SurfaceTowerFloor p ρ W) (N : Subgroup F)

abbrev numberedFloor : ChainFormData p := al p L.s L.ab L.ψ N
def as_Φ : (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen L.g 0)) → padicIntMvPowerSeries p L.h) ≃ₗ[padicIntMvPowerSeries p L.h] L.P :=
  LinearEquiv.funCongrLeft (padicIntMvPowerSeries p L.h) (padicIntMvPowerSeries p L.h) (eG L.g)
theorem as_Φ_apply (k : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen L.g 0)) → padicIntMvPowerSeries p L.h) (j : ProPSurfaceGroupDuality.Gen L.g 0) :
    as_Φ L k j = k (eG L.g j) := rfl
theorem isChainOf_numbered_iff (y : W) (k : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen L.g 0)) → padicIntMvPowerSeries p L.h) :
    IsChainOf₂ p L.s L.ψ y k ↔ L.IsCrossedHomChain y (as_Φ L k) := by
  refine forall_congr' fun φ => imp_congr_right fun _ => ?_
  rw [← (eG L.g).sum_comp]
  simp [dotProduct, as_Φ_apply]
theorem as_J : L.ChainSpan N = Submodule.map (as_Φ L).toLinearMap (numberedFloor L N).J := by
  show _ = Submodule.map (as_Φ L).toLinearMap (Submodule.span (padicIntMvPowerSeries p L.h) _)
  rw [Submodule.map_span]
  unfold UniformWeightSurfaceGroups.SurfaceTowerFloor.ChainSpan
  congr 1
  ext k
  constructor
  · rintro ⟨y, hy, hk⟩
    exact ⟨(as_Φ L).symm k, ⟨y, hy, (isChainOf_numbered_iff L y _).2 (by simpa using hk)⟩, by simp⟩
  · rintro ⟨k, ⟨y, hy, hk⟩, rfl⟩
    exact ⟨y, hy, (isChainOf_numbered_iff L y _).1 hk⟩
theorem as_memJ (k : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen L.g 0)) → padicIntMvPowerSeries p L.h) :
    as_Φ L k ∈ L.ChainSpan N ↔ k ∈ (numberedFloor L N).J := by
  rw [as_J]
  exact ⟨fun ⟨x, hx, e⟩ => (as_Φ L).injective e ▸ hx, fun hk => ⟨k, hk, rfl⟩⟩
theorem as_d (k : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen L.g 0)) → padicIntMvPowerSeries p L.h) : L.d (as_Φ L k) = (numberedFloor L N).d k := by
  show _ = ∑ r, k r * (th p (L.ab (L.s ((eG L.g).symm r))) - 1)
  rw [← (eG L.g).sum_comp]
  simp [UniformWeightSurfaceGroups.SurfaceTowerFloor.d, dotProduct, ProPSurfaceGroupDuality.bd, UniformWeightSurfaceGroups.SurfaceTowerFloor.u, L.ψ_eq, as_Φ_apply, mul_comm]
theorem as_b (k k' : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen L.g 0)) → padicIntMvPowerSeries p L.h) :
    L.b (as_Φ L k) (as_Φ L k') = (numberedFloor L N).b k k' := by
  show _ = ∑ r, inv p L.h (k' r) * ∑ l, ProPSurfaceGroupDuality.ChainToCochainMatrix L.u ((eG L.g).symm r) ((eG L.g).symm l) * k l
  rw [← (eG L.g).sum_comp]
  simp only [UniformWeightSurfaceGroups.SurfaceTowerFloor.b, ProPSurfaceGroupDuality.bf, dotProduct, Matrix.mulVec, as_Φ_apply, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← (eG L.g).sum_comp]
  simp
theorem as_rel : as_Φ L (numberedFloor L N).ρ = L.rel := by
  funext j
  show ProPSurfaceGroupDuality.rho L.u ((eG L.g).symm (eG L.g j)) = _
  rw [Equiv.symm_apply_apply]; rfl
theorem as_nil (k : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen L.g 0)) → padicIntMvPowerSeries p L.h) (hk : (numberedFloor L N).Nil k) :
    L.Nil (as_Φ L k) := by
  obtain ⟨c, hc⟩ : ∃ c : padicIntMvPowerSeries p L.h, k = c • fun r => ProPSurfaceGroupDuality.rho L.u ((eG L.g).symm r) := hk
  refine ⟨c, ?_⟩
  exact ((congrArg (as_Φ L) hc).trans ((as_Φ L).map_smul c _)).trans (congrArg (c • ·) (as_rel L N))

theorem as_tr : Tr_Cut p := by
  intro H0 F _ _ _ ρ W N L r hS
  obtain ⟨h4, hr, hn, c, E, e1, e2, e3, e4, e5, e6, e7⟩ := hS
  let E' : (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen L.g 0)) → padicIntMvPowerSeries p L.h) →ₗ[padicIntMvPowerSeries p L.h]
    (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen L.g 0)) → padicIntMvPowerSeries p L.h) := E
  have hE : ∀ k, ((as_Φ L).toLinearMap ∘ₗ E' ∘ₗ (as_Φ L).symm.toLinearMap) (as_Φ L k) = as_Φ L (E' k) := by
    intro k; simp
  refine ⟨h4, ?_, fun z hz hw => ?_, c, (as_Φ L).toLinearMap ∘ₗ E' ∘ₗ (as_Φ L).symm.toLinearMap,
    fun y => ?_, ?_, fun y => ?_, fun y z => ?_, fun y => ?_, fun z hz => ?_, fun z hd hw => ?_⟩
  · rw [as_J]; exact (LinearEquiv.finrank_map_eq (as_Φ L) _).trans hr
  · obtain ⟨z, rfl⟩ := (as_Φ L).surjective z
    exact as_nil L N z (hn z ((as_memJ L N z).1 hz) fun w hw' =>
      (as_b L N z w).symm.trans (hw _ ((as_memJ L N w).2 hw')))
  · obtain ⟨y, rfl⟩ := (as_Φ L).surjective y
    rw [hE, as_d L N]; exact e1 y
  · rw [← as_rel L N]; exact (hE _).trans ((congrArg (as_Φ L) e2).trans (map_zero _))
  · obtain ⟨y, rfl⟩ := (as_Φ L).surjective y
    rw [hE, hE, ← map_smul]; exact congrArg _ (e3 y)
  · obtain ⟨y, rfl⟩ := (as_Φ L).surjective y
    obtain ⟨z, rfl⟩ := (as_Φ L).surjective z
    rw [hE, hE, as_b L N, as_b L N]; exact e4 y z
  · obtain ⟨y, rfl⟩ := (as_Φ L).surjective y
    obtain ⟨a, ha, hm⟩ := e5 y
    refine ⟨a, ha, ?_⟩
    rw [hE]; exact (as_memJ L N _).2 hm
  · obtain ⟨z, rfl⟩ := (as_Φ L).surjective z
    rw [hE, ← map_smul, ← map_sub]
    exact as_nil L N _ (e6 z ((as_memJ L N z).1 hz))
  · obtain ⟨z, rfl⟩ := (as_Φ L).surjective z
    rw [hE]
    refine (congrArg _ (e7 z ((as_d L N z).symm.trans hd) fun w hw' => ?_)).trans (map_zero _)
    exact (as_b L N z w).symm.trans (hw _ ((as_memJ L N w).2 hw'))

end
end AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly

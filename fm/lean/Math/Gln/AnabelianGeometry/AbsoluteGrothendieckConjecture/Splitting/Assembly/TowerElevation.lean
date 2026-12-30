import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Assembly.Transfer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorActionStatements

namespace AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] {ρ : H0 →* MulAut F} {W V N : Subgroup F} (L : UniformWeightSurfaceGroups.SurfaceTowerFloor p ρ W)

theorem as_D_one (A : SurfaceGroupFreeCover.Act L V) : A.D 1 = 0 := by
  have h := A.D_mul 1 1
  have h1 := A.degree_distinguished_class 1
  have h2 : th p (L.ab ((1 : W) : F)) = 1 := by rw [← L.ψ_eq, map_one, Units.val_one]
  rw [mul_one, h2, one_smul] at h
  exact left_eq_add.1 h

theorem as_rel_mem (A : SurfaceGroupFreeCover.Act L V) : L.rel ∈ L.ChainSpan N :=
  Submodule.subset_span ⟨1, N.one_mem, (A.Related_iff_class_eq 1 _).2 (by
    rw [as_D_one]; exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self _))⟩

theorem as_cl_mem (A : SurfaceGroupFreeCover.Act L V) {k k' : L.P} (hk : k ∈ L.ChainSpan N) (e : SurfaceGroupFreeCover.cl L k' = SurfaceGroupFreeCover.cl L k) : k' ∈ L.ChainSpan N := by
  have h : k' - k ∈ Submodule.span (padicIntMvPowerSeries p L.h) {L.rel} := (Submodule.Quotient.eq _).1 e
  have h2 : k' - k ∈ L.ChainSpan N := (Submodule.span_le.2 (Set.singleton_subset_iff.2 (as_rel_mem L A))) h
  simpa using (L.ChainSpan N).add_mem h2 hk

theorem as_tau_J (A : SurfaceGroupFreeCover.Act L V) (hNW : N ≤ W) (hN : ∀ v ∈ V, ∀ y ∈ N, v * y * v⁻¹ ∈ N) (v : V) {k : L.P}
    (hk : k ∈ L.ChainSpan N) : ∃ k' ∈ L.ChainSpan N, A.τ v (SurfaceGroupFreeCover.cl L k) = SurfaceGroupFreeCover.cl L k' := by
  induction hk using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, hx⟩ := hx
    let y' : W := ⟨v * y * (v : F)⁻¹, hNW (hN v v.2 y hy)⟩
    obtain ⟨k', hk'⟩ := Submodule.mkQ_surjective _ (A.D y')
    refine ⟨k', Submodule.subset_span ⟨y', hN v v.2 y hy, (A.Related_iff_class_eq y' k').2 hk'⟩, ?_⟩
    rw [(A.Related_iff_class_eq y x).1 hx, A.τ_D v y y' rfl]; exact hk'.symm
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, e⟩ := hx
    obtain ⟨b, hb, e'⟩ := hy
    exact ⟨a + b, add_mem ha hb, by rw [map_add, map_add, e, e', map_add]⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, e⟩ := hx
    exact ⟨A.θ v c • a, Submodule.smul_mem _ _ ha, by rw [map_smul, A.τ_smul, e, map_smul]⟩

theorem as_mem_rad (k : L.P) : k ∈ Submodule.map (as_Φ L).toLinearMap (numberedFloor L N).rad ↔
    k ∈ L.ChainSpan N ∧ ∀ w ∈ L.ChainSpan N, L.b k w = 0 := by
  obtain ⟨k, rfl⟩ := (as_Φ L).surjective k
  have : as_Φ L k ∈ Submodule.map (as_Φ L).toLinearMap (numberedFloor L N).rad ↔ k ∈ (numberedFloor L N).rad :=
    ⟨fun ⟨x, hx, e⟩ => (as_Φ L).injective e ▸ hx, fun hk => ⟨k, hk, rfl⟩⟩
  rw [this, as_memJ]
  refine (ChainComplexLemmas.ap_mem_rad (numberedFloor L N) (v := k)).trans ?_
  refine and_congr_right fun _ => ⟨fun h w hw => ?_, fun h w hw => ?_⟩
  · obtain ⟨w, rfl⟩ := (as_Φ L).surjective w
    rw [as_b L N]; exact h w ((as_memJ L N w).1 hw)
  · exact (as_b L N k w).symm.trans (h _ ((as_memJ L N w).2 hw))

theorem as_kept (A : SurfaceGroupFreeCover.Act L V) (hNW : N ≤ W) (hN : ∀ v ∈ V, ∀ y ∈ N, v * y * v⁻¹ ∈ N)
    (hd : ∀ z ∈ L.ChainSpan N, L.d z = 0) : L.Kept V (Submodule.map (as_Φ L).toLinearMap (numberedFloor L N).rad) := by
  intro v hv y y' k k' e _ hk hk' hm
  rw [as_mem_rad] at hm ⊢
  have e1 : SurfaceGroupFreeCover.cl L k' = A.τ ⟨v, hv⟩ (SurfaceGroupFreeCover.cl L k) := by
    rw [(A.Related_iff_class_eq y k).1 hk, (A.Related_iff_class_eq y' k').1 hk', A.τ_D ⟨v, hv⟩ y y' e]
  obtain ⟨k1, hk1, e2⟩ := as_tau_J L A hNW hN ⟨v, hv⟩ hm.1
  have hJ : k' ∈ L.ChainSpan N := as_cl_mem L A hk1 (e1.trans e2)
  refine ⟨hJ, fun w hw => ?_⟩
  obtain ⟨w0, hw0, e3⟩ := as_tau_J L A hNW hN (⟨v, hv⟩ : V)⁻¹ hw
  have e4 : SurfaceGroupFreeCover.cl L w = A.τ ⟨v, hv⟩ (SurfaceGroupFreeCover.cl L w0) := by
    rw [← e3]
    show _ = (A.τ ⟨v, hv⟩ * A.τ (⟨v, hv⟩ : V)⁻¹) (SurfaceGroupFreeCover.cl L w)
    rw [← map_mul, mul_inv_cancel, map_one]; rfl
  rw [← A.bilinear_class k' w (hd _ hJ) (hd _ hw), e1, e4, A.bilinear_action _ _ _ (by rw [A.degree_class, hd _ hm.1])
    (by rw [A.degree_class, hd _ hw0]), A.bilinear_class k w0 (hd _ hm.1) (hd _ hw0), hm.2 w0 hw0, map_zero]

theorem as_tow_le (hT : ∀ i, tow p ρ V (i + 1) < tow p ρ V i) (i : ℕ) : tow p ρ V i ≤ V := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (hT i).le.trans ih

theorem towerElevation_of_floorSatisfiesDuality (hSub : UniformWeightSurfaceGroups.SubAuxiliaryStatement p) (hTow : UniformWeightSurfaceGroups.TowerProperty p) (hRk : UniformWeightSurfaceGroups.InvariantRankDivisibleByIndex p) (hCov : SurfaceGroupFreeCover.OpenSubgroupFormUnitIndex p)
    (hAct : SurfaceGroupFreeCover.Act_Cut p) (hOk : FloorSatisfiesDuality p) (hS : Small_Cut p) : Elv_Cut p := by
  intro H0 F _ _ _ _ _ _ ρ g a b s hH hN V hV
  obtain ⟨i0, hi⟩ := hS H0 F ρ g a b s hH hN V hV
  refine ⟨i0, fun i hi' L => ⟨(hi i hi' L).1, ?_⟩⟩
  obtain ⟨h4, hle⟩ := hi i hi' L
  obtain ⟨hT, -, -, -⟩ := hTow H0 F ρ g a b s hH V hV
  have hnorm : ∀ v ∈ V, ∀ j, ∀ y ∈ tow p ρ V j, v * y * v⁻¹ ∈ tow p ρ V j := fun v hv j =>
    (hT j).2.2.1 v fun y => ⟨fun h => by
      have := V.mul_mem (V.mul_mem (V.inv_mem hv) h) hv
      simpa [mul_assoc] using this, fun h => V.mul_mem (V.mul_mem hv h) (V.inv_mem hv)⟩
  have hNW : TowerIntersection p ρ V ≤ tow p ρ V i := iInf_le _ i
  have hNn : ∀ v ∈ V, ∀ y ∈ TowerIntersection p ρ V, v * y * v⁻¹ ∈ TowerIntersection p ρ V := fun v hv y hy =>
    Subgroup.mem_iInf.2 fun j => hnorm v hv j y (Subgroup.mem_iInf.1 hy j)
  have hL := (hT i).2.2.2.2 L
  obtain ⟨A⟩ := hAct hCov H0 F ρ V (tow p ρ V i) L hH.1.2.2.1 hV (hSub H0 F ρ g a b s hH V hV).1 (hT i).1
    (as_tow_le (fun j => (hT j).2.1) i) (fun v hv => hnorm v hv i) hL.2.2.2.1 (by omega)
  have hO : (numberedFloor L (TowerIntersection p ρ V)).Ok := (hOk F _ _ L.g L.h L.s L.ab L.ψ hH.1.2.2.1 (hT i).1 L.sys
    ⟨L.hom, L.onto, L.ψ_eq⟩ fun y _ hy => hL.2.2.1 y hy).1
  have hd : ∀ z ∈ L.ChainSpan (TowerIntersection p ρ V), L.d z = 0 := fun z hz => by
    obtain ⟨z, rfl⟩ := (as_Φ L).surjective z
    rw [as_d L (TowerIntersection p ρ V)]; exact hO.2.2.2.2.2.2 z ((as_memJ L _ z).1 hz)
  obtain ⟨t, ht⟩ := hRk H0 F ρ g a b s hH V hV i L
    (Submodule.map (as_Φ L).toLinearMap (numberedFloor L (TowerIntersection p ρ V)).rad) h4
    ⟨_, ChainComplexLemmas.ap_rho_mem_rad _ hO, as_rel L _⟩ (fun z hz => hd z ((as_mem_rad L z).1 hz).1) (as_kept L A hNW hNn hd)
  have ht' : rkRad p (al p L.s L.ab L.ψ (TowerIntersection p ρ V)) = t * (tow p ρ V i).relIndex V + 1 :=
    (LinearEquiv.finrank_map_eq (as_Φ L) _).symm.trans ht
  rcases t with _ | t
  · simpa using ht'
  · exfalso; rw [ht'] at hle; nlinarith

end
end AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainAction.FormIdentities

namespace AbsoluteGrothendieck.WeightTowerSplitting.Real
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules Matrix
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W : Subgroup F} {g h : ℕ} {s : ProPSurfaceGroupDuality.Gen g 0 → W} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ}

theorem re_cob (hC : Chr p W ab ψ) : ProPSurfaceGroupDuality.IsCoc ψ fun v : W => (ψ v : padicIntMvPowerSeries p h) - 1 :=
  ⟨(TorsionPointWeights.continuous_groupRing_character hC).sub continuous_const, fun v w => by simp only [map_mul, Units.val_mul]; ring⟩

theorem re_cob_chain (hC : Chr p W ab ψ) {y : W} {k : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h}
    (hk : IsChainOf₂ p s ψ y k) :
    th p (ab y) - 1 = ∑ r, (th p (ab (s ((eG g).symm r))) - 1) * k r := by
  have e := hk _ (re_cob hC)
  simp only [hC.2.2] at e
  exact e

theorem re_span (hP : ProP p F) (hW : IsOpen (W : Set F)) (hS : Sys p W g s) (hC : Chr p W ab ψ)
    (a : Fin h → ℤ_[p]) : ∃ c : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → ℤ_[p],
      a = ∑ r, c r • ab (s ((eG g).symm r)) := by
  obtain ⟨v, hv, hva⟩ := hC.2.1 a
  obtain ⟨k, hk⟩ := re_chain hP hW hS hC ⟨v, hv⟩
  have e := congrArg (DeterminantFactorization.lin p) (re_cob_chain hC hk)
  have hG := DeterminantFactorization.w64_GR p h
  refine ⟨fun r => MvPowerSeries.constantCoeff (k r), ?_⟩
  rw [re_lin_sub, re_lin_one, re_lin_sum] at e
  simp only [ChainComplexLemmas.ap_th_grp] at e
  rw [(hG.2.2.1 _).2, sub_zero, hva] at e
  rw [e]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hG.2.2.2.2.1, re_lin_sub, (hG.2.2.1 _).2, re_lin_one, sub_zero, map_sub, (hG.2.2.1 _).1, map_one, sub_self,
    zero_smul, zero_add]

theorem isCoc_comp_dotProduct_rho_eq_zero_via_fox (hP : ProP p F) (hW : IsOpen (W : Set F)) (hS : Sys p W g s) (hC : Chr p W ab ψ)
    {φ : W → padicIntMvPowerSeries p h} (hφ : ProPSurfaceGroupDuality.IsCoc ψ φ) : (φ ∘ s) ⬝ᵥ ProPSurfaceGroupDuality.rho (ψ ∘ s) = 0 := by
  haveI : CompactSpace W := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen W hW).isCompact
  have hrel : ProPSurfaceGroupDuality.surfaceRelator₄ (ψ ∘ s) = 1 := by rw [surfaceRelator_comp_monoidHom, (TorsionPointWeights.pres_of_sys hS).1, map_one]
  have hL := (ProPSurfaceGroupDuality.cuspGroupConditionsImply_holds p W g 0 s (TorsionPointWeights.proP_of_isOpen_subgroup₂ hP hW) (TorsionPointWeights.pres_of_sys hS) (padicIntMvPowerSeries p h)
    ((ProPSurfaceGroupDuality.coefficientProperties_holds p).2 h).1 ψ (TorsionPointWeights.continuous_groupRing_character hC)).1 φ hφ
  rw [← (ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ _ g 0 (ψ ∘ s) hrel).1]
  exact hL

theorem re_rho_chain (hP : ProP p F) (hW : IsOpen (W : Set F)) (hS : Sys p W g s) (hC : Chr p W ab ψ)
    (N : Subgroup F) : IsChainOf₂ p s ψ 1 (al p s ab ψ N).ρ := by
  intro φ hφ
  rw [crossedHom_groupRing_map_one hφ, ← isCoc_comp_dotProduct_rho_eq_zero_via_fox hP hW hS hC hφ, dotProduct, ← (eG g).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [al]

theorem re_memJ {N : Subgroup F} {y : W} (hy : (y : F) ∈ N) {k : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h}
    (hk : IsChainOf₂ p s ψ y k) : k ∈ (al p s ab ψ N).J :=
  Submodule.subset_span (R := padicIntMvPowerSeries p h) (s := {k | ∃ y : W, (y : F) ∈ N ∧ IsChainOf₂ p s ψ y k}) ⟨y, hy, hk⟩

theorem re_J_d (hC : Chr p W ab ψ) {N : Subgroup F} (hN : ∀ y ∈ W, y ∈ N → ab y = 0) :
    ∀ z ∈ (al p s ab ψ N).J, (al p s ab ψ N).d z = 0 := by
  intro z hz
  have hle : (al p s ab ψ N).J ≤ LinearMap.ker (ChainComplexLemmas.boundaryLinearMap (al p s ab ψ N)) := by
    refine Submodule.span_le.2 ?_
    rintro k ⟨y, hyN, hk⟩
    show (al p s ab ψ N).d k = 0
    have e := re_cob_chain hC hk
    rw [hN y y.2 hyN, ChainComplexLemmas.ap_th_grp, ((DeterminantFactorization.w64_GR p) h).1, sub_self, ← (eG g).sum_comp] at e
    simp only [Equiv.symm_apply_apply] at e
    rw [re_d N hC]
    simp only [dotProduct, ProPSurfaceGroupDuality.bd, Function.comp_apply, hC.2.2]
    exact e.symm
  exact hle hz

theorem re_inv_dot (hC : Chr p W ab ψ) (w : ProPSurfaceGroupDuality.Gen g 0 → padicIntMvPowerSeries p h) :
    ProPSurfaceGroupDuality.bd (ψ ∘ s)⁻¹ ⬝ᵥ (fun j => inv p h (w j)) = inv p h (ProPSurfaceGroupDuality.bd (ψ ∘ s) ⬝ᵥ w) := by
  rw [re_bd_inv hC]
  simp only [dotProduct, ← ChainComplexLemmas.inversionAlgHom_apply, map_sum, map_mul]

theorem involution_form_eq_form_inv (hS : Sys p W g s) (hC : Chr p W ab ψ) (v w : ProPSurfaceGroupDuality.Gen g 0 → padicIntMvPowerSeries p h) :
    inv p h (ProPSurfaceGroupDuality.bf (ψ ∘ s) w fun j => inv p h (v j)) = ProPSurfaceGroupDuality.bf (ψ ∘ s)⁻¹ (fun j => inv p h (w j)) v := by
  simp only [ProPSurfaceGroupDuality.bf]
  rw [(re_base hS hC).2]
  simp only [dotProduct, mulVec, Matrix.map_apply, ← ChainComplexLemmas.inversionAlgHom_apply, map_sum, map_mul]
  simp only [ChainComplexLemmas.inversionAlgHom_apply, ChainComplexLemmas.ap_inv_inv]

theorem floorSatisfiesDuality_holds₂ : FloorSatisfiesDuality p := by
  intro F _ _ _ _ _ _ W N g h s ab ψ hP hW hS hC hN
  haveI : CompactSpace W := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen W hW).isCompact
  have hrel : ProPSurfaceGroupDuality.surfaceRelator₄ (ψ ∘ s) = 1 := by rw [surfaceRelator_comp_monoidHom, (TorsionPointWeights.pres_of_sys hS).1, map_one]
  have hF := ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ _ g 0 (ψ ∘ s) hrel
  have hB := re_base hS hC
  refine ⟨⟨re_span hP hW hS hC, ?_, ?_, ?_, ?_, ?_, ?_⟩, re_chain hP hW hS hC⟩
  · show IsUnit (Matrix.reindex (eG g) (eG g) (ProPSurfaceGroupDuality.ChainToCochainMatrix (ψ ∘ s))).det
    rw [Matrix.det_reindex_self]; exact hF.2.2.2.2.2.2.2.2.1 rfl
  · intro w
    refine (re_b N _ w).trans ?_
    erw [re_rho_e N, re_d N hC w]
    exact (hF.2.2.2.2.2.1 _).trans (re_inv_dot hC _)
  · intro v
    refine (re_b N v _).trans ?_
    erw [re_d N hC v]
    refine Eq.trans ?_ (hF.2.2.2.2.2.2.1 _)
    rw [hB.1, ← re_rho_e (ab := ab) N]
    rfl
  · intro (v : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h) (w : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h)
    have e := hF.2.2.2.2.2.2.2.1 (fun j => v (eG g j)) (fun j => inv p h (w (eG g j)))
    rw [re_inv_dot hC fun j => w (eG g j), ← involution_form_eq_form_inv hS hC (fun j => v (eG g j)) fun j => w (eG g j)] at e
    exact (congrArg₂ (fun x y : padicIntMvPowerSeries p h => x + inv p h y) (re_b N v w) (re_b N w v)).trans (e.trans
      (congrArg₂ (fun x y : padicIntMvPowerSeries p h => -(x * inv p h y)) (re_d N hC v) (re_d N hC w)).symm)
  · exact re_memJ N.one_mem (re_rho_chain hP hW hS hC N)
  · exact re_J_d hC hN
end
end
end AbsoluteGrothendieck.WeightTowerSplitting.Real

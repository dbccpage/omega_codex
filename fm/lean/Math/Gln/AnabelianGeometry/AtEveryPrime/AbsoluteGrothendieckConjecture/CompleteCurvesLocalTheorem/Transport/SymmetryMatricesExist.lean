import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.SymmetryMatricesExist
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.Transport.LiftMatrices

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Filter Topology Matrix
open AbsoluteGrothendieck.L0 hiding Good CtxAtEveryPrime ArithAtEveryPrime IsModAtEveryPrime ModAtEveryPrime PtAtEveryPrime StepAtEveryPrime SymAtEveryPrime TrAtEveryPrime GenusZeroDataExistAtEveryPrime ClassesOfPointAtEveryPrime LiftAtEveryPrime ClassDualityAtEveryPrime DualityThetaCompatibilityAtEveryPrime GenusZeroSectionGivesBlockAtEveryPrime KernelClassesInvariantAtEveryPrime
  StepsExistAtEveryPrime StepPropertiesAtEveryPrime DeepAtEveryPrime MultiplicityDropsAtEveryPrime FamilyContainsLevelAtEveryPrime TransportPreservesMultiplicityAtEveryPrime TransportsAndPairsExistAtEveryPrime NoUniversalUnramifiedNormAtEveryPrime CofinalityStatementAtEveryPrime LevelEtaRankOneAtEveryPrime IsChowAtEveryPrime AbelRelationGenusZeroAtEveryPrime ChowFormGenusZeroAtEveryPrime OldEtaComponentsGrowthBoundAtEveryPrime
open AbsoluteGrothendieck.TransportRankOne (latticeMapMatrix₂ iA)
open AbsoluteGrothendieck.TransportRankOne.Tra (inertiaConjEquiv κ_coe isCj_kappa isOpen_image_inertiaConjEquiv isOpen_preimage_inertiaConjEquiv isLocallyConstant_toZModPow_of_isHom₂ fin_castAdd_zero_eq₂ psh_eq psh_th continuous_padicInt_linearEquiv
  ab_conj_eq_of_isHom rowCombinationLinearMap vM_qM_padicInt_cast mapRescaleRingHom rescaleMap_es rescaleMap_C rescaleMap_X rescaleMap_injective rescaleMap_rescaleMap_symm hol_rescaleMap Th_map_rescaleMap coeff_rescaleMap
  onS_pshC onS_th_sub_one rankOneBaseCp_iota_eq₂ finrank_eq_of_semilinear_bijective hol_mulVec Th_mulVec_of_intertwines)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tr_mat_atEveryPrime {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1} (y : SymAtEveryPrime M M1) {act c up U act1 c1 up1 U1}
    (hD : Up.TransportRankOne.DataAtEveryPrime p M.up act c up U) (hD1 : Up.TransportRankOne.DataAtEveryPrime p M1.up act1 c1 up1 U1) :
    ∃ (Φ : Matrix (Fin M1.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (padicIntMvPowerSeries p M1.h)) (Φ' : Matrix (Fin M.FreeModuleRank₂) (Fin M1.FreeModuleRank₂) (padicIntMvPowerSeries p M1.h)),
      tr_Inv (binomialSubstRingHom (latticeMapMatrix₂ p y.q)) (ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x : Set X.P.F) M.D (ClosedSurfaceGroupGalois.Up.L0.Rad X1.P.x : Set X1.P.F) M1.D Φ Φ' ∧
      (∀ r, ∃ v1 ∈ M1.up.V, X1.pr v1 = y.φ (X.pr (M.up.b r)) ∧ (fun i => Φ i r) = M1.D v1) ∧
      (∀ v ∈ M.up.V, ∀ v1 ∈ M1.up.V, X1.pr v1 = y.φ (X.pr v) →
        M1.D v1 - Φ *ᵥ (fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) ∈ M1.C) ∧
      (∀ r, ∑ i, Φ i r * (th p (M1.δ i) - 1) = binomialSubstRingHom (latticeMapMatrix₂ p y.q) (th p (M.δ r) - 1)) ∧
      ∀ r, ∑ i, Φ' i r * binomialSubstRingHom (latticeMapMatrix₂ p y.q) (th p (M.δ i) - 1) = th p (M1.δ r) - 1 := by
  have hth : ∀ a, binomialSubstRingHom (latticeMapMatrix₂ p y.q) (th p a) = th p (y.q a) := fun a => by rw [← psh_eq, psh_th]
  have hv : ∀ v ∈ M.up.V, X.pr v ∈ M.V := fun v h => (M.hV v).1 h
  have hv1 : ∀ v ∈ M1.up.V, X1.pr v ∈ M1.V := fun v h => (M1.hV v).1 h
  have hq : ∀ v ∈ M.up.V, ∀ v1 ∈ M1.up.V, X1.pr v1 = y.φ (X.pr v) → M1.up.ab v1 = y.q (M.up.ab v) :=
    fun v h v1 h1 e => by rw [M1.hab _ h1, M.hab _ h, e, y.hq _ (hv v h)]
  have hi : ∀ v ∈ M.up.V, ∀ v1 ∈ M1.up.V, X.pr v = tr_inv_atEveryPrime y (X1.pr v1) ↔ X1.pr v1 = y.φ (X.pr v) :=
    fun v h v1 h1 => ⟨fun e => by rw [e, tr_phi_inv_atEveryPrime y (hv1 _ h1)], fun e => by rw [e, tr_inv_phi_atEveryPrime y (hv _ h)]⟩
  have h1 : y.φ 1 = 1 := by
    have := y.mul 1 M.V.one_mem 1 M.V.one_mem
    rw [mul_one] at this
    exact mul_eq_left.mp this.symm
  obtain ⟨Φ, a1, a2⟩ := exists_fox_matrix_of_lift_atEveryPrime hD hD1 y.φ y.bij.mapsTo y.mul y.cont (binomialSubstRingHom (latticeMapMatrix₂ p y.q)) (RingHom.id _)
    (fun k f hf => binomialSubstRingHom_mem_pow _ k hf) (fun _ _ h => h) (fun v => y.q (M.up.ab v))
    (fun i => ⟨((continuous_apply i).comp (continuous_padicInt_linearEquiv y.q)).comp_continuousOn
      (continuousOn_pi.mpr fun j => (hD.1.2.2.1 j).1), fun a ha b hb => by
        beta_reduce
        rw [abelianCoords_mul hD.1.2.2.1 ha hb, map_add]; rfl⟩) (fun v _ => hth _)
    (fun v h v1 h1 e => congrArg (th p) (hq v h v1 h1 e))
  obtain ⟨Φ', b1, b2⟩ := exists_fox_matrix_of_lift_atEveryPrime hD1 hD (tr_inv_atEveryPrime y) (fun _ h => tr_inv_mem_atEveryPrime y h) (fun _ h _ h' => tr_inv_mul_atEveryPrime y h h')
    (tr_inv_cont_atEveryPrime y) (RingHom.id _) (binomialSubstRingHom (latticeMapMatrix₂ p y.q)) (fun _ _ h => h) (fun k f hf => binomialSubstRingHom_mem_pow _ k hf) M1.up.ab
    hD1.1.2.2.1 (fun _ _ => rfl) (fun v1 h1 v h e => by rw [hth, hq v h v1 h1 ((hi v h v1 h1).1 e)])
  have db := Up.TransportRankOne.Tra.foxDerivative_basis_atEveryPrime M.up act c up U hD
  have db1 := Up.TransportRankOne.Tra.foxDerivative_basis_atEveryPrime M1.up act1 c1 up1 U1 hD1
  refine ⟨Φ, Φ', ⟨fun v h => ?_, fun v h => ?_, fun r => ?_, fun r => ?_⟩, a1, fun v h v1 h1 e => ?_,
    fun r => ?_, fun r => ?_⟩
  · obtain ⟨b, hb, e⟩ := a2 v (M.up.cap.1 h) 1 (one_mem _) (by rw [(X.pr_ker v).2 h, h1, map_one])
    exact ⟨1, one_mem _, b, hb, (sub_eq_iff_eq_add'.2 (sub_eq_iff_eq_add.1 e)).symm⟩
  · obtain ⟨b, hb, e⟩ := b2 v (M1.up.cap.1 h) 1 (one_mem _)
      ((hi 1 (one_mem _) v (M1.up.cap.1 h)).2 (by rw [(X1.pr_ker v).2 h, map_one, h1]))
    exact ⟨1, one_mem _, b, hb, (sub_eq_iff_eq_add'.2 (sub_eq_iff_eq_add.1 e)).symm⟩
  · obtain ⟨v, h, e, ec⟩ := b1 r
    obtain ⟨b, hb, e2⟩ := a2 v h _ (M1.up.b r).2 ((hi v h _ (M1.up.b r).2).1 e)
    exact ⟨b, hb, by rw [ec, ← db1 r]; exact e2⟩
  · obtain ⟨v, h, e, ec⟩ := a1 r
    obtain ⟨b, hb, e2⟩ := b2 v h _ (M.up.b r).2 ((hi _ (M.up.b r).2 v h).2 e)
    refine ⟨b, hb, ?_⟩
    rw [ec, ← e2, show M.D (M.up.b r) = _ from db r]
    congr 1
    funext i
    simp [Pi.single_apply, apply_ite (binomialSubstRingHom (latticeMapMatrix₂ p y.q))]
  · obtain ⟨b, hb, e2⟩ := a2 v h v1 h1 e
    simp only [psh_eq]
    exact (show M1.D v1 - _ = M1.D b from e2) ▸ Submodule.subset_span ⟨b, hb, rfl⟩
  · obtain ⟨v, h, e, ec⟩ := a1 r
    have := Up.TransportRankOne.Tra.dZ_foxDerivative_eq_th_sub_one₃_atEveryPrime M1.up act1 c1 up1 U1 hD1 v h
    rw [hq _ (M.up.b r).2 v h e, ← hth] at this
    rw [map_sub, map_one]
    exact Eq.trans (Finset.sum_congr rfl fun i _ => by rw [congrFun ec i]; rfl) this
  · obtain ⟨v, h, e, ec⟩ := b1 r
    have := congrArg (binomialSubstRingHom (latticeMapMatrix₂ p y.q)) (Up.TransportRankOne.Tra.dZ_foxDerivative_eq_th_sub_one₃_atEveryPrime M.up act c up U hD v h)
    rw [map_sub, map_one, hth, ← hq v h _ (M1.up.b r).2 ((hi v h _ (M1.up.b r).2).1 e), dZ, map_sum] at this
    exact Eq.trans (Finset.sum_congr rfl fun i _ => by rw [congrFun ec i, map_mul]; rfl) this

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr

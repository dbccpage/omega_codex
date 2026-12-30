import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Transport.SenOperatorsOnCycles
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Transport.SymmetryEquivariance
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Transport.SymmetryMatrixExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Transport.SenOperatorsModuloCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Transport.CuspSections

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Tr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 Filter Topology Matrix
open AbsoluteGrothendieck.L0 hiding Good CtxAtEveryPrime ArithAtEveryPrime IsModAtEveryPrime ModAtEveryPrime PtAtEveryPrime StepAtEveryPrime SymAtEveryPrime TrAtEveryPrime GenusZeroDataExistAtEveryPrime ClassesOfPointAtEveryPrime LiftAtEveryPrime ClassDualityAtEveryPrime DualityThetaCompatibilityAtEveryPrime GenusZeroSectionGivesBlockAtEveryPrime KernelClassesInvariantAtEveryPrime
  StepsExistAtEveryPrime StepPropertiesAtEveryPrime DeepAtEveryPrime MultiplicityDropsAtEveryPrime FamilyContainsLevelAtEveryPrime TransportPreservesMultiplicityAtEveryPrime TransportsAndPairsExistAtEveryPrime NoUniversalUnramifiedNormAtEveryPrime CofinalityStatementAtEveryPrime LevelEtaRankOneAtEveryPrime IsChowAtEveryPrime AbelRelationGenusZeroAtEveryPrime ChowFormGenusZeroAtEveryPrime OldEtaComponentsGrowthBoundAtEveryPrime
open AbsoluteGrothendieck.TransportRankOne (latticeMapMatrix₂ iA)
open AbsoluteGrothendieck.TransportRankOne.Tra (inertiaConjEquiv κ_coe isCj_kappa isOpen_image_inertiaConjEquiv isOpen_preimage_inertiaConjEquiv isLocallyConstant_toZModPow_of_isHom₂ fin_castAdd_zero_eq₂ psh_eq psh_th continuous_padicInt_linearEquiv
  ab_conj_eq_of_isHom rowCombinationLinearMap vM_qM_padicInt_cast mapRescaleRingHom rescaleMap_es rescaleMap_C rescaleMap_X rescaleMap_injective rescaleMap_rescaleMap_symm hol_rescaleMap Th_map_rescaleMap coeff_rescaleMap
  onS_pshC onS_th_sub_one rankOneBaseCp_iota_eq₂ finrank_eq_of_semilinear_bijective hol_mulVec Th_mulVec_of_intertwines)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem tr_core_atEveryPrime (hEx : ClosedGroupDataExistAtEveryPrime p) (hCL : ClassesOfPointAtEveryPrime p) (hCu : CuspStatementAtEveryPrime p) {X X1 : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {M1 : ModAtEveryPrime X1}
    {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} (t : TrAtEveryPrime z z1) :
    ∃ (Φ : Matrix (Fin M1.FreeModuleRank) (Fin M.FreeModuleRank) (padicIntMvPowerSeries p M1.h)) (Φ' : Matrix (Fin M.FreeModuleRank) (Fin M1.FreeModuleRank) (padicIntMvPowerSeries p M1.h)),
      tr_Inv (binomialSubstRingHom (latticeMapMatrix₂ p t.y.q)) (Up.L0.Rad X.P.x : Set X.P.F) M.D (Up.L0.Rad X1.P.x : Set X1.P.F) M1.D Φ Φ' ∧
      (∀ v ∈ M.up.V, ∀ v1 ∈ M1.up.V, X1.pr v1 = t.y.φ (X.pr v) →
        M1.D v1 - Φ *ᵥ (fun r => psh p (latticeMapMatrix₂ p t.y.q) (M.D v r)) ∈ M1.C) ∧
      (∀ r, ∑ i, Φ i r * (th p (M1.δ i) - 1) = binomialSubstRingHom (latticeMapMatrix₂ p t.y.q) (th p (M.δ r) - 1)) ∧
      (∀ r, ∑ i, Φ' i r * binomialSubstRingHom (latticeMapMatrix₂ p t.y.q) (th p (M.δ i) - 1) = th p (M1.δ r) - 1) ∧
      ∀ w, dd z.β M.δ w = 0 → tr_Th z1.T (tr_G (tr_Γ_atEveryPrime t) (Φ.map (tr_k z1.G.io z1.β)) w) -
        tr_G (tr_Γ_atEveryPrime t) (Φ.map (tr_k z1.G.io z1.β)) (tr_Th z.T w) -
        (PowerSeries.C (z1.G.io (chi p t.y.σ) * t.γ (∑ j, z.G.θ j * z.G.io (t.a j))) * PowerSeries.X :
          PowerSeries z1.G.CC) • tr_G (tr_Γ_atEveryPrime t) (Φ.map (tr_k z1.G.io z1.β)) w ∈ z1.C := by
  have h3 : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le; have h2 : 2 ≤ p := X.hyp.1.1; omega
  obtain ⟨act, c, up, U, hP, hF, hB, hc, hG⟩ := (((hEx.2.2.2 X).2.2 M).2.2.2.2 z).2
  obtain ⟨act1, c1, up1, U1, hP1, hF1, hB1, hc1, hG1⟩ := (((hEx.2.2.2 X1).2.2 M1).2.2.2.2 z1).2
  have hD : Up.TransportRankOne.DataAtEveryPrime p M.up act c up U := ⟨hF.1, hF.2, hB⟩
  have hD1 : Up.TransportRankOne.DataAtEveryPrime p M1.up act1 c1 up1 U1 := ⟨hF1.1, hF1.2, hB1⟩
  obtain ⟨Φ, Φ', i1, i2, i3, i4, i5⟩ := tr_mat_atEveryPrime t.y hD hD1
  refine ⟨Φ, Φ', i1, i3, i4, i5, fun w hw => ?_⟩
  obtain ⟨H0, hH0⟩ := tr_tw_ex_atEveryPrime t.y act act1
  obtain ⟨Ha, hHa, ha⟩ := t.ha
  have hH : tr_Tw_atEveryPrime t.y act act1 (H0 ⊓ Ha) := ⟨hH0.1.inter hHa, fun τ hτ => hH0.2 τ hτ.1⟩
  have hn : ∀ τ : padicInertiaSubgroup p, ∃ nn : Fin M1.FreeModuleRank → padicIntMvPowerSeries p M1.h, τ ∈ H0 ⊓ Ha → ∀ r,
      auxiliaryActionDatum p act1 U1 (inertiaConjEquiv t.y.σ τ) (fun i => Φ i r) -
      (th p (t.y.q (M.ab (t.y.u τ))) • Φ *ᵥ (fun j => psh p (latticeMapMatrix₂ p t.y.q) (U τ j r)) -
        psh p (latticeMapMatrix₂ p t.y.q) (dZ p M.δ fun j => U τ j r) • nn) ∈ M1.C := fun τ => by
    by_cases hτ : τ ∈ H0 ⊓ Ha
    · obtain ⟨nn, h⟩ := tr_equiv_atEveryPrime hH hP hD hD1 Φ i2 i3 hτ
      exact ⟨nn, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hτ⟩
  choose nn hnn using hn
  obtain ⟨⟨g, n, α, β, y, m1, m2⟩, m3⟩ := hCu X1 M1
  obtain ⟨-, -, -, -, hR, hC, -, m4⟩ := m3 g n α β y m1 m2
  obtain ⟨af, tf, H1, -, -, hH1, -, -, m5, -⟩ := m4 z1
  obtain ⟨t1, u1, hL⟩ : ∃ t u, isLogHodgeTateDecomposition p M1.d M1.e c1 up1 t u := by
    obtain ⟨_, _, _, _, -, hSen⟩ := hB1.2
    exact hSen.2.2.2.2.1
  obtain ⟨q1, q2⟩ := senOperator_defect_on_koszul_cycles_and_order_zero_jets_atEveryPrime h3 hB hB1 t.y.σ (latticeMapMatrix₂ p t.y.q) (H1 := H1 ⊓ act1.G) (symmetry_intertwines_actions_atEveryPrime hH hP hP1)
    (hH1.inter act1.G_open) M.δ Φ (fun τ => t.y.q (M.ab (t.y.u τ)))
    (fun l => chi p t.y.σ * ∑ j, t.N l j * t.y.σ • t.a j) nn (fun f => M1.D (y f))
    (fun f σ => M1.up.ab (tf f σ)) af
    (fun τ hτ m => Up.TransportRankOne.Tra.boundary_moduleAction_comm_atEveryPrime M.up act c up U hD (hH.2 τ hτ).1 m) (fun τ hτ r => hC ▸ hnn τ hτ r)
    (fun τ hτ l => by
      rw [hc1, t.lat.2.2, tr_chi_conj]
      simp only [ha τ hτ.2, galois_smul_mul_padicComplex₃, galois_smul_sum_padicComplex, galois_smul_sub_padicComplex, tr_chi_fix, inertiaConj_smul_smul, tr_N_fix_atEveryPrime hH hP hG hG1 t.lat hτ,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring)
    (fun f σ hσ => by
      obtain ⟨-, -, e1, e2⟩ := m5 f ⟨σ, hF1.1.1 hσ.2⟩ hσ.1
      exact ⟨(hF1.2.2.2.2.2 ⟨σ, hF1.1.1 hσ.2⟩ hσ.2 _ (y f).2).symm.trans e1, fun j => (hc1 j _).trans (e2 j)⟩)
    hL _ rfl
  obtain ⟨s1, ⟨B, s2⟩, -⟩ := tr_pt_atEveryPrime z1 hCL hCu
  obtain ⟨r0, hr0⟩ := tr_del_ne_atEveryPrime hCL z
  have hW : ∀ f, (fun r => onZ z1.G.io z1.β (M1.D (y f) r)) ∈ z1.C := fun f => Submodule.subset_span ⟨_, hR f, rfl⟩
  obtain ⟨j1, -, j3⟩ := (W71.restrictionToSigmaRingHom_holds p M1.d M1.e c1 up1 z1.G.CC z1.G.io z1.G.θ).2.2.2 act1 t1 u1 hB1.1 hL
  have hβ : beta p z1.G.io z1.G.θ c1 = z1.β := funext fun a => by simp only [beta, ClosedSurfaceGroupGalois.L0.PtAtEveryPrime.β, hc1]
  rw [hβ] at j1 j3
  simp only [← tr_j_apply] at j1 j3
  have jC : ∀ a, tr_j z1.G.io z1.β (MvPowerSeries.C a) = PowerSeries.C (z1.G.io a) := fun a => by
    rw [tr_j_apply, onS, MvPowerSeries.map_C, MvPowerSeries.subst_C]; rfl
  generalize hΩ : ((Φ.map (MvPowerSeries.map (GaussFieldAbelConverse.zc p))).map (senDerivation₂ p M1.d M1.e c1 t1) + _ - _ - _ :
    Matrix (Fin M1.FreeModuleRank) (Fin M.FreeModuleRank) (padicComplexPowerSeries p M1.h)) = Ω at q1 q2
  rw [← semilinearMatrix_series_commutator]
  have e : ∀ Ω', Ω' = Ω.map (tr_j z1.G.io z1.β) → tr_G (tr_Γ_atEveryPrime t) Ω' w ∈ z1.C := by
    rintro _ rfl
    refine tr_cyc (tr_Γ_atEveryPrime t) (rescaleMap_injective _ _ (tr_chi_ne_atEveryPrime t)) (Ω.map (tr_j z1.G.io z1.β)) s1 s2
      (d := fun r => es (z.β (M.δ r)) - 1) hr0
      (fun k r l => ?_) (fun r => jet_span_mem_mod_X_pow _ _ _ hW 0 (q2 r)) hw
    obtain ⟨u, hu, v', e⟩ := jet_span_mem_mod_X_pow _ _ _ hW k (q1 k r l)
    refine ⟨u, hu, v', Eq.trans (funext fun i => ?_) e⟩
    rw [tr_G_apply, tr_G_apply, RingHom.map_mulVec]
    refine congrFun (congrArg _ (funext fun s => ?_)) i
    rw [Function.comp_apply, tr_j_psh_atEveryPrime t hCL]
    refine congrArg _ ?_
    simp only [← tr_k_th_atEveryPrime hCL z, W71.Ch.koszulContraction, single_one_dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      map_sub (tr_j _ _), map_mul, Pi.single_apply, apply_ite (tr_j z.G.io z.β), map_one, map_zero]
    rfl
  refine e _ (Matrix.ext fun a b => ?_)
  rw [← hΩ]
  have e5 : z1.G.io (chi p t.y.σ) * t.γ (∑ j, z.G.θ j * z.G.io (t.a j)) =
      ∑ l, z1.G.io (chi p t.y.σ * ∑ j, t.N l j * t.y.σ • t.a j) * z1.G.θ l := by
    simp only [map_sum, map_mul, t.γ_θ, t.mapEmbeddingEqSmul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e5]
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    map_sub (tr_j _ _), map_add (tr_j _ _), map_mul (tr_j _ _), map_sum (tr_j _ _), j1, j3, jC, tr_j_psh_atEveryPrime t hCL, ClosedSurfaceGroupGalois.L0.PtAtEveryPrime.T,
    ← tr_j_apply, map_sum PowerSeries.C, map_mul PowerSeries.C, Finset.sum_mul, mul_assoc]
  rfl

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Tr

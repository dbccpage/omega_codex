import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.InverseTransportMatrix
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.TransportMatrixEquivariance


namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem transportedActionReduction_holds₃_atEveryPrime : TransportedActionReductionAtEveryPrime p := by
  intro hO1A hEqvG X X1 M M1 y act c up U act1 c1 up1 U1 hD hD1
  have h3 : 2 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le; have h2 : 2 ≤ p := X.hyp.1.1; omega
  refine ⟨dZ_foxDerivation_eq_th_sub_one_atEveryPrime M act c up U hD, fun Ψ Ψ' hΨ => transportMatrix_unique_atEveryPrime M M1 y Ψ Ψ' hΨ (foxDerivation_basis_eq_single₂_atEveryPrime M act c up U hD), ?_⟩
  obtain ⟨D', U'', hF', hG''⟩ := exists_galoisData_transportedBasis_atEveryPrime y act act1 hD.1 hD1.1
  have hGal : galoisOpenActionCocycleData p M.h M.R act (commonTwistSubgroupAtEveryPrime y act act1) (transportedActionMatrixAtEveryPrime y U'') :=
    galoisData_comp_inertiaConj y.σ act (conjugatedAction₃AtEveryPrime y act act1) (commonTwistSubgroupAtEveryPrime y act act1) (isOpen_commonTwistSubgroup_atEveryPrime y act act1)
      (fun _ h => mem_actionGroup_of_commonTwistSubgroup_atEveryPrime y act act1 h) (fun _ h => inertiaConj_mem_conjugatedTwistSubgroup_atEveryPrime y act act1 h) (fun _ h => matrix_conjugatedAction_inertiaConj_atEveryPrime y act act1 h)
      U'' hG''
  have hHT := hD.2.2.1
  obtain ⟨H1, T', n1, c', hSen⟩ := hO1A p h3 M.d M.e act c up hHT M.R (commonTwistSubgroupAtEveryPrime y act act1) (transportedActionMatrixAtEveryPrime y U'') hGal
  have hBare : Bare p M.d M.e M.R act c up (transportedActionMatrixAtEveryPrime y U'') T' := ⟨hHT, commonTwistSubgroupAtEveryPrime y act act1, H1, n1, c', hGal, hSen⟩
  obtain ⟨hHT1, H0', H1', n1', c1', -, hSen1⟩ := hD1.2.2
  have hinv := symmetryFoxMatrix_mul_inverse₂_atEveryPrime M M1 y act c up U act1 c1 up1 U1 hD hD1
  refine ⟨symmetryFoxMatrix₂AtEveryPrime M M1 y, inverseSymmetryFoxMatrix₂AtEveryPrime M M1 y, transportedActionMatrixAtEveryPrime y U'', T', commonTwistSubgroupAtEveryPrime y act act1, hinv.1, hinv.2,
    foxDerivation_eq_symmetryFoxMatrix_mulVec_atEveryPrime M M1 y act c up U act1 c1 up1 U1 hD hD1, fun r => sum_symmetryFoxMatrix_mul_th_sub_one₂_atEveryPrime M M1 y act c up U act1 c1 up1 U1 hD hD1 r,
    hBare, isOpen_commonTwistSubgroup_atEveryPrime y act act1, fun σ hσ m => dZ_omv_eq_atEveryPrime M act c up U hD (mem_actionGroup_of_commonTwistSubgroup_atEveryPrime y act act1 hσ) m,
    fun σ hσ m hm => omv_transportedActionMatrix_of_ker_atEveryPrime y act act1 hF' hD hσ m hm, fun t1 u1 hL => ?_⟩
  refine hEqvG h3 M.d M.e M1.d M1.e act act1 c up c1 up1 hHT hHT1 y.σ (inertiaConjEquiv y.σ) (latticeMapMatrix₂ p y.q) (commonTwistSubgroupAtEveryPrime y act act1)
    (isCj_kappa y.σ) (intertwines_commonTwistSubgroup_atEveryPrime M M1 y act act1 hD.1 hD1.1) M.R M1.R (commonTwistSubgroupAtEveryPrime y act act1) H1 H0' H1' (transportedActionMatrixAtEveryPrime y U'') U1 T'
    M1.T n1 n1' c' c1' hSen hSen1 0 ((symmetryFoxMatrix₂AtEveryPrime M M1 y).map (iA p))
    (fun i j => AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback.map_padicInt_mem_tateAlgebraEqualRadius _ (AbsoluteGrothendieck.AbelRelationTateTwists.U.levelRadius_pos₃ 0).le (AbsoluteGrothendieck.AbelRelationTateTwists.U.levelRadius_lt_one 0))
    (fun τ hτ => ?_) t1 u1 hL
  have e1 : ((symmetryFoxMatrix₂AtEveryPrime M M1 y).map (iA p)).map (semilinearSeriesAction₂ p act1 (inertiaConjEquiv y.σ τ)) =
      ((symmetryFoxMatrix₂AtEveryPrime M M1 y).map (openActionSubst p act1 (inertiaConjEquiv y.σ τ))).map (iA p) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, iA_eq_mvPowerSeries_map]
    exact AbsoluteGrothendieck.SenSplittingMarkedGroup.O.semilinearSeriesAction_map_iota act1 _ _
  rw [e1]
  unfold cocycleOverPadicComplex
  rw [iA_eq_mvPowerSeries_map, ← Matrix.map_mul, ← Matrix.map_mul,
    symmetryFoxMatrix_equivariant_atEveryPrime y act act1 hF' hD hD1 hτ]

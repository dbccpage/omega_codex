import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PolydiscTransport.TransportMatrixEquivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.Cocycle
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.TwoTateTwists.PowerSeriesLift.FieldConstants
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Jets.SubstitutionBaseChange

namespace AbsoluteGrothendieck.TransportRankOne.Tra
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
  Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem iA_eq_mvPowerSeries_map {h : ℕ} : (iA p : padicIntMvPowerSeries p h → padicComplexPowerSeries p h) = MvPowerSeries.map (rankOneBaseCp p).ι := rfl

theorem transportedActionReduction_holds₃ : TransportedActionReduction p := by
  intro hO1A hEqvG X X1 M M1 y act c up U act1 c1 up1 U1 hD hD1
  have h3 : 3 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le; have h2 : p ≠ 2 := X.hyp.1.1; omega
  refine ⟨dZ_foxDerivation_eq_th_sub_one M act c up U hD, fun Ψ Ψ' hΨ => transportMatrix_unique M M1 y Ψ Ψ' hΨ (foxDerivation_basis_eq_single₂ M act c up U hD), ?_⟩
  obtain ⟨D', U'', hF', hG''⟩ := exists_galoisData_transportedBasis y act act1 hD.1 hD1.1
  have hGal : galoisOpenActionCocycleData p M.h M.R act (commonTwistSubgroup y act act1) (transportedActionMatrix y U'') :=
    galoisData_comp_inertiaConj y.σ act (conjugatedAction₃ y act act1) (commonTwistSubgroup y act act1) (isOpen_commonTwistSubgroup y act act1)
      (fun _ h => mem_actionGroup_of_commonTwistSubgroup y act act1 h) (fun _ h => inertiaConj_mem_conjugatedTwistSubgroup y act act1 h) (fun _ h => matrix_conjugatedAction_inertiaConj y act act1 h)
      U'' hG''
  have hHT := hD.2.2.1
  obtain ⟨H1, T', n1, c', hSen⟩ := hO1A p h3 M.d M.e act c up hHT M.R (commonTwistSubgroup y act act1) (transportedActionMatrix y U'') hGal
  have hBare : Bare p M.d M.e M.R act c up (transportedActionMatrix y U'') T' := ⟨hHT, commonTwistSubgroup y act act1, H1, n1, c', hGal, hSen⟩
  obtain ⟨hHT1, H0', H1', n1', c1', -, hSen1⟩ := hD1.2.2
  have hinv := symmetryFoxMatrix_mul_inverse₂ M M1 y act c up U act1 c1 up1 U1 hD hD1
  refine ⟨symmetryFoxMatrix₂ M M1 y, inverseSymmetryFoxMatrix₂ M M1 y, transportedActionMatrix y U'', T', commonTwistSubgroup y act act1, hinv.1, hinv.2,
    foxDerivation_eq_symmetryFoxMatrix_mulVec M M1 y act c up U act1 c1 up1 U1 hD hD1, fun r => sum_symmetryFoxMatrix_mul_th_sub_one₂ M M1 y act c up U act1 c1 up1 U1 hD hD1 r,
    hBare, isOpen_commonTwistSubgroup y act act1, fun σ hσ m => dZ_omv_eq M act c up U hD (mem_actionGroup_of_commonTwistSubgroup y act act1 hσ) m,
    fun σ hσ m hm => omv_transportedActionMatrix_of_ker y act act1 hF' hD hσ m hm, fun t1 u1 hL => ?_⟩
  refine hEqvG h3 M.d M.e M1.d M1.e act act1 c up c1 up1 hHT hHT1 y.σ (inertiaConjEquiv y.σ) (latticeMapMatrix₂ p y.q) (commonTwistSubgroup y act act1)
    (isCj_kappa y.σ) (intertwines_commonTwistSubgroup M M1 y act act1 hD.1 hD1.1) M.R M1.R (commonTwistSubgroup y act act1) H1 H0' H1' (transportedActionMatrix y U'') U1 T'
    M1.T n1 n1' c' c1' hSen hSen1 0 ((symmetryFoxMatrix₂ M M1 y).map (iA p))
    (fun i j => AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback.map_padicInt_mem_tateAlgebraEqualRadius _ (AbsoluteGrothendieck.AbelRelationTateTwists.U.levelRadius_pos₃ 0).le (AbsoluteGrothendieck.AbelRelationTateTwists.U.levelRadius_lt_one 0))
    (fun τ hτ => ?_) t1 u1 hL
  have e1 : ((symmetryFoxMatrix₂ M M1 y).map (iA p)).map (semilinearSeriesAction₂ p act1 (inertiaConjEquiv y.σ τ)) =
      ((symmetryFoxMatrix₂ M M1 y).map (openActionSubst p act1 (inertiaConjEquiv y.σ τ))).map (iA p) := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, iA_eq_mvPowerSeries_map]
    exact AbsoluteGrothendieck.SenSplittingMarkedGroup.O.semilinearSeriesAction_map_iota act1 _ _
  rw [e1]
  unfold cocycleOverPadicComplex
  rw [iA_eq_mvPowerSeries_map, ← Matrix.map_mul, ← Matrix.map_mul,
    symmetryFoxMatrix_equivariant y act act1 hF' hD hD1 hτ]

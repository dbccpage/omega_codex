import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.Top
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound Matrix Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem topP_of (hO : OpenGroupStatement) (hL : LinkStatement p) : SplittingForCleanPairs p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hH hW c0 hc V W hV R m b q hb d e act ab c up hP hK hHT
  obtain ⟨D, U, hD, hU⟩ := hL H0 F ρ g n α β x hH hW c0 hc V W hV R m b q hb _ act ab hP hK
  have hp3 : 3 ≤ p := by
    have h1 := (Fact.out : p.Prime).two_le
    have h2 := hH.1.1
    omega
  obtain ⟨h1, h2⟩ := hO p hp3 d e act c up hHT
  exact ⟨D, U, hD, h1, fun Fr S O hN hs L Y C0 hC => ((h2 Fr S O hN hs).2 L Y C0 hC).2 _ act.G U hU⟩

theorem picardReductionImplication_of_cleanPairs (hP : CleanPairExists p) (hT : SplittingForCleanPairs p) : OpenPairDataExist p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hH hW c0 hc V W hV hVW
  obtain ⟨⟨R, m, b, q, hb⟩, d, e, act, ab, c, up, h1, h2, h3, h4⟩ :=
    hP H0 F ρ g n α β x hH hW c0 hc V W hV hVW
  obtain ⟨D, U, h5, h6⟩ := hT H0 F ρ g n α β x hH hW c0 hc V W hV R m b q hb d e act ab c up h1 h2 h4
  exact ⟨R, m, b, q, d, e, act, ab, c, up, D, U, hb, h1, h2, h3, h4, h5, h6⟩

theorem pairEx_of (hE : StableSubspaceWeightBasis p) (hT : TateTwistNoInvariants p) (hZ : WeightOneOccursOfTateVanishing p) (hB : BasicProperties₂ p)
    (hC : CleanQuotientHodgeTateData p) : CleanPairExists p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hH hW c0 hc V W hV hVW
  obtain ⟨R, m, b, q, hb⟩ := hB H0 F ρ g n α β x hH hW c0 hc V W hV hVW
  exact ⟨⟨R, m, b, q, hb⟩, hC hE hT H0 F ρ hH.1 hW V W hV hVW R b hb.2.1
    (hZ hT H0 F ρ g n α β x hH hW c0 hc V hV)⟩

theorem fn_ofTop {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) :
    (ofTop p act).fn = act := funext fun σ => (ofTop p act).fn_mem (Subgroup.mem_top σ)

theorem actionMatrix_ofTop {h : ℕ} (act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)) :
    openActionMatrixEntry p (ofTop p act) = latticeActionMatrixEntry p act := by
  funext σ i j
  unfold openActionMatrixEntry latticeActionMatrixEntry
  rw [fn_ofTop]

theorem graphGivesLevelTrees_reduction : SpecialCaseStatement p := by
  intro d e act c up
  have hG : (ofTop p act).G = ⊤ := rfl
  have hs : openActionSubst p (ofTop p act) = latticeActionSubst p act := by
    funext σ f
    simp only [openActionSubst, latticeActionSubst, actionMatrix_ofTop]
  have hA : semilinearSeriesAction₂ p (ofTop p act) = inertiaPowerSeriesAction p act := by
    funext σ f
    simp only [semilinearSeriesAction₂, inertiaPowerSeriesAction, actionMatrix_ofTop]
  refine ⟨?_, fun R H0 H1 U T0 n1 c' => ⟨?_, ?_⟩⟩
  · simp only [openActionHodgeTateData, isHodgeTateDatum, fn_ofTop, hG, Subgroup.mem_top, forall_true_left]
  · simp only [galoisOpenActionCocycleData, hasGaloisHodgeTateJetsCocycle, hs, actionMatrix_ofTop, hG, le_top, and_true]
  · have hV : semilinearVectorAction₂ p (ofTop p act) U = inertiaTwistedVectorAction p act U := by
      funext σ v
      simp only [semilinearVectorAction₂, inertiaTwistedVectorAction, hA]
    simp only [isSenOperatorOnSeries, isSenOperatorPowerSeries, isSenOperatorAtRadius₄, isSenOperatorPowerSeriesAtRadius, hasSenDerivativeAtRadius, hasSenDerivativePowerSeries, hA, hV]
end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.Top

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LevelSeparationConsequences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ThreeFormsVanishing.Conclusion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LatticeCellBound.Conclusion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.BoxBound.Conclusion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.CellBoundOnGroups.Conclusion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.Axioms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.Axioms

namespace AbsoluteGrothendieck.SecondMomentDistributions
variable (p : ℕ) [Fact p.Prime]

theorem vanishingOfOrderTwoGrowth_holds : VanishingOfOrderTwoGrowth p :=
  AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing.lt_L3_of (p := p) (AbsoluteGrothendieck.SecondMomentDistributions.D.d_D1_thm (p := p)) (AbsoluteGrothendieck.SecondMomentDistributions.D.locallyConstantHasLevel_holds (p := p))
    (AbsoluteGrothendieck.SecondMomentDistributions.D.levelFourierExpansion_holds (p := p)) (AbsoluteGrothendieck.SecondMomentDistributions.D.existsLevelCharacters_holds (p := p)) (AbsoluteGrothendieck.SecondMomentDistributions.D.fourierBoundCellRestriction_holds (p := p))
    (AbsoluteGrothendieck.SecondMomentDistributions.D.orderTwoGrowthPushforward_holds (p := p)) (AbsoluteGrothendieck.SecondMomentDistributions.D.existsClopenIndicator_holds (p := p)) (AbsoluteGrothendieck.SecondMomentDistributions.D.vanishingOfLocalVanishing_holds (p := p))
    (AbsoluteGrothendieck.SecondMomentDistributions.D.vanishing_of_cell_vanishing (p := p)) (AbsoluteGrothendieck.SecondMomentDistributions.U.u_U1_thm (p := p)) (AbsoluteGrothendieck.SecondMomentDistributions.U.u_U2_thm (p := p))
    (AbsoluteGrothendieck.SecondMomentDistributions.U.principalUnitSeparation_holds (p := p)) (latticeOrbitBound_holds p) (AbsoluteGrothendieck.SecondMomentDistributions.LatticeOrbitSums.commutingPermOrbitSumBound_holds (p := p))
    (AbsoluteGrothendieck.SecondMomentDistributions.StationaryPhase.stationaryPhase_holds (p := p)) (AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion.W_thm (p := p))

theorem sharpPrincipalUnitMassBound_holds : SharpPrincipalUnitMassBound p :=
  AbsoluteGrothendieck.SecondMomentDistributions.LatticeCellBound.L4C_full (p := p) (AbsoluteGrothendieck.SecondMomentDistributions.BoxBound.planarPushforwardMeanBound_holds p) (vanishingOfOrderTwoGrowth_holds p)

theorem groupTwoEigenformLemma_holds : GroupTwoEigenformLemma p :=
  AbsoluteGrothendieck.SecondMomentDistributions.CellBoundOnGroups.G4_thm (p := p) (sharpPrincipalUnitMassBound_holds p) (latticeOrbitBound_holds p) (AbsoluteGrothendieck.SecondMomentDistributions.U.u_U1_thm (p := p))
    (AbsoluteGrothendieck.SecondMomentDistributions.D.existsClopenIndicator_holds (p := p)) (AbsoluteGrothendieck.SecondMomentDistributions.U.formUniqueness_holds₂ (p := p))

theorem presentationImpAbelianFree_holds : PresentationImpHypotheses p := AbsoluteGrothendieck.SecondMomentDistributions.MM.Pres_thm (p := p)
theorem surfaceGroupSecondMoment_holds : SurfaceGroupSecondMoment p := AbsoluteGrothendieck.SecondMomentDistributions.MM.Surf_thm (p := p)
theorem freeness_holds₂ : FreenessStatement p := AbsoluteGrothendieck.SecondMomentDistributions.MM.Free_thm (p := p)

theorem orderTwoGrowthExample_holds : OrderTwoGrowthExample p := AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion.L3_Inst (p := p)
theorem orderTwoGrowthCounterexample_holds : CounterexampleWithoutOrderTwoGrowth p := AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion.orderTwoGrowth_counterexample (p := p)
theorem sharpMassBoundExample_holds : SharpMassBoundExample p := AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion.L4C_Inst (p := p)
theorem sharpMassBoundCounterexample_holds : SharpMassBoundFailsWithoutFreeness p := AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion.sharpMassBound_counterexample (p := p)

end AbsoluteGrothendieck.SecondMomentDistributions

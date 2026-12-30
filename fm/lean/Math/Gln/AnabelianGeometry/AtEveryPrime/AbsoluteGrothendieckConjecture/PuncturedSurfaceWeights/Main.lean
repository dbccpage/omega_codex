import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.RankFormulas.OpenGroupMultiplicities
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspWeights.EigenhomomorphismsKillCusps
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspWeights.GenusZeroWeights
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.OpenStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspDistributions.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IsotypicProjector.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.WeightOrthogonality.Assembly
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.ActionOnDouble.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.WeightOfLifts.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.DistributionPerCusp.Main

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def distributionPerCuspOfCuspSupportAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    GaloisEigenclassElements p ρ ⊆ Cusp x → OneDistributionPerCusp p H0 F ρ x

def genusZeroWeightsOfCuspSupportAtEveryPrime : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x →
    GaloisEigenclassElements p ρ ⊆ Cusp x → g = 0 → OnlyWeightsZeroOne p ρ

theorem uniformWeightsOfCuspSupport_of_clauses_atEveryPrime (hRHF : RiemannHurwitzFree p) (hU1i : distributionPerCuspOfCuspSupportAtEveryPrime p) (hG0 : genusZeroWeightsOfCuspSupportAtEveryPrime p) : UniformWeightsOfCuspSupportAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hZ
  exact ⟨hU1i H0 F ρ g n α β x hM hZ, RankFormulas.uniformWeightsOpenGroups_of_riemannHurwitzFree_atEveryPrime p hRHF hM.1 x hZ, hG0 H0 F ρ g n α β x hM hZ⟩

theorem uniformWeightsOfNoStableClass_of_cuspSupport_atEveryPrime (hcuspSupport : CuspSupportOfNoStableClassAtEveryPrime p) (hU1Z : UniformWeightsOfCuspSupportAtEveryPrime p) : UniformWeightsOfNoStableClassAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hNS
  exact hU1Z H0 F ρ g n α β x hM (hcuspSupport H0 F ρ g n α β x hM hNS)

theorem cuspSupportOfNoStableClass_of_filtration_atEveryPrime (hDBL : ExistsSurfaceDouble p) (hGRP : MaximalityPassesToDouble p) (hLOC : LocalPropertyAtEveryPrime p) (hSC : SC_Cut_atEveryPrime p)
    (hFIN : AuxiliaryFinalStatementAtEveryPrime p) : CuspSupportOfNoStableClassAtEveryPrime p :=
  OrthogonalWeightsDouble.cusp_support_of_no_stable_class_of_hypotheses_atEveryPrime p hDBL hGRP (ActionOnDouble.phi_main_of_atEveryPrime p hLOC) hSC hFIN (AbsoluteGrothendieck.ProcyclicUniformWeights.Top.orthogonalProcyclicFiniteness_holds p)

theorem supportFinitelyManyProcyclic_of_sharpCount_atEveryPrime (hDBL : ExistsSurfaceDouble p) (hGRP : MaximalityPassesToDouble p) (hLOC : LocalPropertyAtEveryPrime p) (hSC : SC_Cut_atEveryPrime p)
    (hFIN : AuxiliaryFinalStatementAtEveryPrime p) (hKR3 : OrthogonalProcyclicSharpCount p) : SupportFinitelyManyProcyclicAtEveryPrime p :=
  OrthogonalWeightsDouble.z1fin_of_atEveryPrime p hDBL hGRP (ActionOnDouble.phi_main_of_atEveryPrime p hLOC) hSC hFIN hKR3

theorem cuspSupportTripod_of_sharpCount_atEveryPrime (hDBL : ExistsSurfaceDouble p) (hGRP : MaximalityPassesToDouble p) (hCuspFormOfCuspidalRep : CuspPropertiesAtEveryPrime p) (hLOC : LocalPropertyAtEveryPrime p)
    (hSC : SC_Cut_atEveryPrime p) (hORC : CuspLiftsOrthogonal p) (hKR3 : OrthogonalProcyclicSharpCount p) : CuspSupportTripodAtEveryPrime p :=
  OrthogonalWeightsDouble.z03_of_atEveryPrime p hDBL hGRP hCuspFormOfCuspidalRep (ActionOnDouble.phi_main_of_atEveryPrime p hLOC) hSC hORC hKR3

theorem cuspDifferenceLowersWeight_holds₂_atEveryPrime : CuspPropertiesAtEveryPrime p := CuspGroups₂.cusp_main_of_atEveryPrime p (SurfaceGroupDouble.dbl_main p)

theorem cuspSupportOfNoStableClass_of_localVanishing_atEveryPrime (hLOC : LocalPropertyAtEveryPrime p) : CuspSupportOfNoStableClassAtEveryPrime p :=
  cuspSupportOfNoStableClass_of_filtration_atEveryPrime p (SurfaceGroupDouble.dbl_main p) (CuspGroups₂.grp_main p) hLOC (WeightOfLifts.sc_main_atEveryPrime p) (CuspGroups₂.fin_main_atEveryPrime p)

theorem supportFinitelyManyProcyclic_of_localVanishing_atEveryPrime (hLOC : LocalPropertyAtEveryPrime p) : SupportFinitelyManyProcyclicAtEveryPrime p :=
  supportFinitelyManyProcyclic_of_sharpCount_atEveryPrime p (SurfaceGroupDouble.dbl_main p) (CuspGroups₂.grp_main p) hLOC (WeightOfLifts.sc_main_atEveryPrime p) (CuspGroups₂.fin_main_atEveryPrime p)
    (orthogonal_procyclic_sharp_count p)

theorem cuspSupportTripod_of_localVanishing_atEveryPrime (hLOC : LocalPropertyAtEveryPrime p) : CuspSupportTripodAtEveryPrime p :=
  cuspSupportTripod_of_sharpCount_atEveryPrime p (SurfaceGroupDouble.dbl_main p) (CuspGroups₂.grp_main p) (cuspDifferenceLowersWeight_holds₂_atEveryPrime p) hLOC (WeightOfLifts.sc_main_atEveryPrime p)
    (ORC.cusp_lifts_orthogonal p) (orthogonal_procyclic_sharp_count p)

theorem genusZeroWeightsOfCuspSupport_of_localVanishing_atEveryPrime (hLOC : LocalPropertyAtEveryPrime p) (hKAP : CuspDistributionOnClassFunctionsAtEveryPrime p) (hLNK : MomentEqIndexMulDistributionAtEveryPrime p) : genusZeroWeightsOfCuspSupportAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hZ
  exact CuspWeights.g0_of_atEveryPrime p (cuspDifferenceLowersWeight_holds₂_atEveryPrime p) hLOC (CuspWeights.eigenhomKillsCusps_holds_atEveryPrime p) (CuspWeights.two_main p) hKAP hLNK H0 F ρ g n α β x
    hM hZ

theorem uniformWeightsOfCuspSupport_of_localVanishing_atEveryPrime (hRHF : RiemannHurwitzFree p) (hLOC : LocalPropertyAtEveryPrime p) (hKAP : CuspDistributionOnClassFunctionsAtEveryPrime p) (hLNK : MomentEqIndexMulDistributionAtEveryPrime p)
    (hU1i : distributionPerCuspOfCuspSupportAtEveryPrime p) : UniformWeightsOfCuspSupportAtEveryPrime p :=
  uniformWeightsOfCuspSupport_of_clauses_atEveryPrime p hRHF hU1i (genusZeroWeightsOfCuspSupport_of_localVanishing_atEveryPrime p hLOC hKAP hLNK)

theorem uniformWeightsOfNoStableClass_of_localVanishing_atEveryPrime (hRHF : RiemannHurwitzFree p) (hLOC : LocalPropertyAtEveryPrime p) (hKAP : CuspDistributionOnClassFunctionsAtEveryPrime p) (hLNK : MomentEqIndexMulDistributionAtEveryPrime p)
    (hU1i : distributionPerCuspOfCuspSupportAtEveryPrime p) : UniformWeightsOfNoStableClassAtEveryPrime p :=
  uniformWeightsOfNoStableClass_of_cuspSupport_atEveryPrime p (cuspSupportOfNoStableClass_of_localVanishing_atEveryPrime p hLOC) (uniformWeightsOfCuspSupport_of_localVanishing_atEveryPrime p hRHF hLOC hKAP hLNK hU1i)

theorem vanishingOfLocalVanishing_holds₂_atEveryPrime : LocalPropertyAtEveryPrime p := CuspGroups₂.loc_main_of_atEveryPrime p (SurfaceGroupDouble.dbl_main p)

theorem cuspSupportOfNoStableClass_holds_atEveryPrime : CuspSupportOfNoStableClassAtEveryPrime p := cuspSupportOfNoStableClass_of_localVanishing_atEveryPrime p (vanishingOfLocalVanishing_holds₂_atEveryPrime p)

theorem supportFinitelyManyProcyclic_holds_atEveryPrime : SupportFinitelyManyProcyclicAtEveryPrime p := supportFinitelyManyProcyclic_of_localVanishing_atEveryPrime p (vanishingOfLocalVanishing_holds₂_atEveryPrime p)

theorem cuspSupportTripod_holds_atEveryPrime : CuspSupportTripodAtEveryPrime p := cuspSupportTripod_of_localVanishing_atEveryPrime p (vanishingOfLocalVanishing_holds₂_atEveryPrime p)

theorem distributionPerCuspOfCuspSupport_of_cuspDistribution_atEveryPrime (hKAP : CuspDistributionOnClassFunctionsAtEveryPrime p) : distributionPerCuspOfCuspSupportAtEveryPrime p := CuspDistributionFormula.oneDistributionPerCusp_of_cuspDistribution_atEveryPrime p (cuspDifferenceLowersWeight_holds₂_atEveryPrime p) hKAP (CharacterAverageTrace.momentEqIndexMulDistribution_holds_atEveryPrime p)

theorem uniformWeightsOfCuspSupport_of_cuspDistribution_atEveryPrime (hRHF : RiemannHurwitzFree p) (hKAP : CuspDistributionOnClassFunctionsAtEveryPrime p) : UniformWeightsOfCuspSupportAtEveryPrime p :=
  uniformWeightsOfCuspSupport_of_localVanishing_atEveryPrime p hRHF (vanishingOfLocalVanishing_holds₂_atEveryPrime p) hKAP (CharacterAverageTrace.momentEqIndexMulDistribution_holds_atEveryPrime p) (distributionPerCuspOfCuspSupport_of_cuspDistribution_atEveryPrime p hKAP)

theorem uniformWeightsOfNoStableClass_of_cuspDistribution_atEveryPrime (hRHF : RiemannHurwitzFree p) (hKAP : CuspDistributionOnClassFunctionsAtEveryPrime p) : UniformWeightsOfNoStableClassAtEveryPrime p :=
  uniformWeightsOfNoStableClass_of_localVanishing_atEveryPrime p hRHF (vanishingOfLocalVanishing_holds₂_atEveryPrime p) hKAP (CharacterAverageTrace.momentEqIndexMulDistribution_holds_atEveryPrime p) (distributionPerCuspOfCuspSupport_of_cuspDistribution_atEveryPrime p hKAP)

theorem uniformWeightsOfCuspSupport_of_riemannHurwitzFree_atEveryPrime (hRHF : RiemannHurwitzFree p) : UniformWeightsOfCuspSupportAtEveryPrime p := uniformWeightsOfCuspSupport_of_cuspDistribution_atEveryPrime p hRHF (CuspDistribution.kap_main_atEveryPrime p)

theorem uniformWeightsOfNoStableClass_of_riemannHurwitzFree_atEveryPrime (hRHF : RiemannHurwitzFree p) : UniformWeightsOfNoStableClassAtEveryPrime p := uniformWeightsOfNoStableClass_of_cuspDistribution_atEveryPrime p hRHF (CuspDistribution.kap_main_atEveryPrime p)

theorem uniformWeightsOfCuspSupport_holds_atEveryPrime : UniformWeightsOfCuspSupportAtEveryPrime p := uniformWeightsOfCuspSupport_of_riemannHurwitzFree_atEveryPrime p (riemannHurwitzFree_holds p)

theorem uniformWeightsOfNoStableClass_holds_atEveryPrime : UniformWeightsOfNoStableClassAtEveryPrime p := uniformWeightsOfNoStableClass_of_riemannHurwitzFree_atEveryPrime p (riemannHurwitzFree_holds p)

end

end AbsoluteGrothendieck.CuspedSurfaceGroupWeights

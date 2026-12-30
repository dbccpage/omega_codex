import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.RankFormulas.TripodHypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.RankFormulas.OpenGroupMultiplicities
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.WeightOrthogonality.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.ActionOnDouble.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.ReducedTree
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspWeights.GenusZeroWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.SectionRetraction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.OpenStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.CuspConjugators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IsotypicProjector.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.DistributionPerCusp.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspDistributions.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.RankFormulas.SchreierFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.WeightOfLifts.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspOrthogonality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.Main

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def distributionPerCuspOfCuspSupport : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    GaloisEigenclassElements p ρ ⊆ Cusp x → OneDistributionPerCusp p H0 F ρ x

def genusZeroWeightsOfCuspSupport : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    GaloisEigenclassElements p ρ ⊆ Cusp x → g = 0 → OnlyWeightsZeroOne p ρ

theorem uniformWeightsOfCuspSupport_of_clauses (hRHF : RiemannHurwitzFree p) (hU1i : distributionPerCuspOfCuspSupport p) (hG0 : genusZeroWeightsOfCuspSupport p) : UniformWeightsOfCuspSupport p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hZ
  exact ⟨hU1i H0 F ρ g n α β x hM hZ, RankFormulas.uniformWeightsOpenGroups_of_riemannHurwitzFree p hRHF hM.1 x hZ, hG0 H0 F ρ g n α β x hM hZ⟩

theorem uniformWeightsOfNoStableClass_of_cuspSupport (hcuspSupport : CuspSupportOfNoStableClass p) (hU1Z : UniformWeightsOfCuspSupport p) : UniformWeightsOfNoStableClass p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hNS
  exact hU1Z H0 F ρ g n α β x hM (hcuspSupport H0 F ρ g n α β x hM hNS)

theorem tripodWeightsZeroOne_of_uniformWeights (hZ03 : CuspSupportTripod p) (hU1Z : UniformWeightsOfCuspSupport p) : TripodWeightsZeroOne p := by
  intro H0 F _ _ _ _ _ _ x y ρ hp h
  have hM := RankFormulas.mHyp_tripod p x y ρ hp h
  exact (hU1Z H0 F ρ 0 3 _ _ _ hM (hZ03 H0 F ρ 0 3 _ _ _ hM rfl rfl)).2.2 rfl

theorem cuspSupportOfNoStableClass_of_filtration (hDBL : ExistsSurfaceDouble p) (hGRP : MaximalityPassesToDouble p) (hLOC : LocalProperty p) (hSC : SC_Cut p)
    (hFIN : AuxiliaryFinalStatement p) : CuspSupportOfNoStableClass p :=
  OrthogonalWeightsDouble.cusp_support_of_no_stable_class_of_hypotheses p hDBL hGRP (ActionOnDouble.phi_main_of p hLOC) hSC hFIN (AbsoluteGrothendieck.ProcyclicUniformWeights.Top.orthogonalProcyclicFiniteness_holds p)

theorem supportFinitelyManyProcyclic_of_sharpCount (hDBL : ExistsSurfaceDouble p) (hGRP : MaximalityPassesToDouble p) (hLOC : LocalProperty p) (hSC : SC_Cut p)
    (hFIN : AuxiliaryFinalStatement p) (hKR3 : OrthogonalProcyclicSharpCount p) : SupportFinitelyManyProcyclic p :=
  OrthogonalWeightsDouble.z1fin_of p hDBL hGRP (ActionOnDouble.phi_main_of p hLOC) hSC hFIN hKR3

theorem cuspSupportTripod_of_sharpCount (hDBL : ExistsSurfaceDouble p) (hGRP : MaximalityPassesToDouble p) (hCuspFormOfCuspidalRep : CuspProperties p) (hLOC : LocalProperty p)
    (hSC : SC_Cut p) (hORC : CuspLiftsOrthogonal p) (hKR3 : OrthogonalProcyclicSharpCount p) : CuspSupportTripod p :=
  OrthogonalWeightsDouble.z03_of p hDBL hGRP hCuspFormOfCuspidalRep (ActionOnDouble.phi_main_of p hLOC) hSC hORC hKR3

theorem characterTreeReduced_holds : TreeReducedNoFixedVertex p := SharpEdgeCount.character_tree_reduced_no_fixed_vertex p

theorem orthogonal_procyclic_sharp_count : OrthogonalProcyclicSharpCount p := SharpEdgeCount.orthogonalProcyclicSharpCount_holds p

theorem cuspDifferenceLowersWeight_holds₂ : CuspProperties p := CuspGroups₂.cusp_main_of p (SurfaceGroupDouble.dbl_main p)

theorem cuspSupportOfNoStableClass_of_localVanishing (hLOC : LocalProperty p) : CuspSupportOfNoStableClass p :=
  cuspSupportOfNoStableClass_of_filtration p (SurfaceGroupDouble.dbl_main p) (CuspGroups₂.grp_main p) hLOC (WeightOfLifts.sc_main p) (CuspGroups₂.fin_main p)

theorem supportFinitelyManyProcyclic_of_localVanishing (hLOC : LocalProperty p) : SupportFinitelyManyProcyclic p :=
  supportFinitelyManyProcyclic_of_sharpCount p (SurfaceGroupDouble.dbl_main p) (CuspGroups₂.grp_main p) hLOC (WeightOfLifts.sc_main p) (CuspGroups₂.fin_main p)
    (orthogonal_procyclic_sharp_count p)

theorem cuspSupportTripod_of_localVanishing (hLOC : LocalProperty p) : CuspSupportTripod p :=
  cuspSupportTripod_of_sharpCount p (SurfaceGroupDouble.dbl_main p) (CuspGroups₂.grp_main p) (cuspDifferenceLowersWeight_holds₂ p) hLOC (WeightOfLifts.sc_main p)
    (ORC.cusp_lifts_orthogonal p) (orthogonal_procyclic_sharp_count p)

theorem genusZeroWeightsOfCuspSupport_of_localVanishing (hLOC : LocalProperty p) (hKAP : KappaProperty p) (hLNK : MomentEqIndexMulDistribution p) : genusZeroWeightsOfCuspSupport p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM hZ
  exact CuspWeights.g0_of p (cuspDifferenceLowersWeight_holds₂ p) hLOC (CuspWeights.eigenhomKillsCusps_holds p) (CuspWeights.two_main p) hKAP hLNK H0 F ρ g n α β x
    hM hZ

theorem tripodWeightsZeroOne_of_genusZeroWeights (hZ03 : CuspSupportTripod p) (hG0 : genusZeroWeightsOfCuspSupport p) : TripodWeightsZeroOne p := by
  intro H0 F _ _ _ _ _ _ x y ρ hp h
  have hM := RankFormulas.mHyp_tripod p x y ρ hp h
  exact hG0 H0 F ρ 0 3 _ _ _ hM (hZ03 H0 F ρ 0 3 _ _ _ hM rfl rfl) rfl

theorem tripodWeightsZeroOne_of_localVanishing (hLOC : LocalProperty p) (hKAP : KappaProperty p) (hLNK : MomentEqIndexMulDistribution p) : TripodWeightsZeroOne p :=
  tripodWeightsZeroOne_of_genusZeroWeights p (cuspSupportTripod_of_localVanishing p hLOC) (genusZeroWeightsOfCuspSupport_of_localVanishing p hLOC hKAP hLNK)

theorem uniformWeightsOfCuspSupport_of_localVanishing (hRHF : RiemannHurwitzFree p) (hLOC : LocalProperty p) (hKAP : KappaProperty p) (hLNK : MomentEqIndexMulDistribution p)
    (hU1i : distributionPerCuspOfCuspSupport p) : UniformWeightsOfCuspSupport p :=
  uniformWeightsOfCuspSupport_of_clauses p hRHF hU1i (genusZeroWeightsOfCuspSupport_of_localVanishing p hLOC hKAP hLNK)

theorem uniformWeightsOfNoStableClass_of_localVanishing (hRHF : RiemannHurwitzFree p) (hLOC : LocalProperty p) (hKAP : KappaProperty p) (hLNK : MomentEqIndexMulDistribution p)
    (hU1i : distributionPerCuspOfCuspSupport p) : UniformWeightsOfNoStableClass p :=
  uniformWeightsOfNoStableClass_of_cuspSupport p (cuspSupportOfNoStableClass_of_localVanishing p hLOC) (uniformWeightsOfCuspSupport_of_localVanishing p hRHF hLOC hKAP hLNK hU1i)

theorem vanishingOfLocalVanishing_holds₂ : LocalProperty p := CuspGroups₂.loc_main_of p (SurfaceGroupDouble.dbl_main p)

theorem cuspSupportOfNoStableClass_holds : CuspSupportOfNoStableClass p := cuspSupportOfNoStableClass_of_localVanishing p (vanishingOfLocalVanishing_holds₂ p)

theorem supportFinitelyManyProcyclic_holds : SupportFinitelyManyProcyclic p := supportFinitelyManyProcyclic_of_localVanishing p (vanishingOfLocalVanishing_holds₂ p)

theorem cuspSupportTripod_holds : CuspSupportTripod p := cuspSupportTripod_of_localVanishing p (vanishingOfLocalVanishing_holds₂ p)

theorem tripodWeightsZeroOne_of_cuspDistribution_of_moment (hKAP : KappaProperty p) (hLNK : MomentEqIndexMulDistribution p) : TripodWeightsZeroOne p :=
  tripodWeightsZeroOne_of_localVanishing p (vanishingOfLocalVanishing_holds₂ p) hKAP hLNK

theorem tripodWeightsZeroOne_of_cuspDistribution (hKAP : KappaProperty p) : TripodWeightsZeroOne p := tripodWeightsZeroOne_of_cuspDistribution_of_moment p hKAP (CharacterAverageTrace.momentEqIndexMulDistribution_holds p)

theorem distributionPerCuspOfCuspSupport_of_cuspDistribution (hKAP : KappaProperty p) : distributionPerCuspOfCuspSupport p := CuspDistributionFormula.oneDistributionPerCusp_of_cuspDistribution p (cuspDifferenceLowersWeight_holds₂ p) hKAP (CharacterAverageTrace.momentEqIndexMulDistribution_holds p)

theorem uniformWeightsOfCuspSupport_of_cuspDistribution (hRHF : RiemannHurwitzFree p) (hKAP : KappaProperty p) : UniformWeightsOfCuspSupport p :=
  uniformWeightsOfCuspSupport_of_localVanishing p hRHF (vanishingOfLocalVanishing_holds₂ p) hKAP (CharacterAverageTrace.momentEqIndexMulDistribution_holds p) (distributionPerCuspOfCuspSupport_of_cuspDistribution p hKAP)

theorem uniformWeightsOfNoStableClass_of_cuspDistribution (hRHF : RiemannHurwitzFree p) (hKAP : KappaProperty p) : UniformWeightsOfNoStableClass p :=
  uniformWeightsOfNoStableClass_of_localVanishing p hRHF (vanishingOfLocalVanishing_holds₂ p) hKAP (CharacterAverageTrace.momentEqIndexMulDistribution_holds p) (distributionPerCuspOfCuspSupport_of_cuspDistribution p hKAP)

theorem tripodWeightsZeroOne_holds : TripodWeightsZeroOne p := tripodWeightsZeroOne_of_cuspDistribution p (CuspDistribution.kap_main p)

theorem uniformWeightsOfCuspSupport_of_riemannHurwitzFree (hRHF : RiemannHurwitzFree p) : UniformWeightsOfCuspSupport p := uniformWeightsOfCuspSupport_of_cuspDistribution p hRHF (CuspDistribution.kap_main p)

theorem uniformWeightsOfNoStableClass_of_riemannHurwitzFree (hRHF : RiemannHurwitzFree p) : UniformWeightsOfNoStableClass p := uniformWeightsOfNoStableClass_of_cuspDistribution p hRHF (CuspDistribution.kap_main p)

theorem riemannHurwitzFree_holds : RiemannHurwitzFree p := RankFormulas.riemann_hurwitz_free p

theorem uniformWeightsOfCuspSupport_holds : UniformWeightsOfCuspSupport p := uniformWeightsOfCuspSupport_of_riemannHurwitzFree p (riemannHurwitzFree_holds p)

theorem uniformWeightsOfNoStableClass_holds : UniformWeightsOfNoStableClass p := uniformWeightsOfNoStableClass_of_riemannHurwitzFree p (riemannHurwitzFree_holds p)

end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights

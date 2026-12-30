import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FromExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0
variable (p : ℕ) [Fact p.Prime]

theorem closedSurface_JN_holds : ModuleJetsOfCycleJets p := ModuleJets.moduleJetsOfCycleJets_holds p
theorem closedSurfaceGroupGalois_CapEx : CapEx_Cut p := OneCuspCover.exists_one_cusp_marked_group p
theorem good_freeModule_of_hodgeTate_jets (B : Base p) (c : Cap p B) (hn : c.n = 1) (hA : ∀ i, AbsoluteGrothendieck.MagnusFoxCusps.AtCusp p c.ρ (c.x i))
    (hB : AbsoluteGrothendieck.UniformWeights.HasHodgeTateMetabelianJets p B.ρ) : Up.L0.Good p c.ρ (Up.L0.Rad c.x) :=
  OneCuspCover.goodOfJetsHodgeTate_holds p B c (closedSurface_JN_holds p (CycleJets.cycleJetsHodgeTate_holds p) B c hn hA hB)
theorem closedSurface_existence : ClosedGroupDataExist p := th_Ex p (closedSurface_JN_holds p)
theorem closedSurface_oneCuspOpenSubgroup : OneCaseStatement p := th_One p (closedSurface_JN_holds p)
theorem closedSurface_transportPreservesMultiplicity : TransportPreservesMultiplicity p := transportPreservesMultiplicity_of_existence p (closedSurface_JN_holds p)
theorem transportMatrixModCusps_holds : TransportMatrixModCusps p := transportMatrixModCusps_of_existence p (closedSurface_JN_holds p)
theorem closedSurface_transportsAndPairsExist : TransportsAndPairsExist p := th_Pair p (closedSurface_JN_holds p)
theorem closedSurface_stepsExist : StepsExist p := th_StepEx p (closedSurface_JN_holds p)
theorem constantClassDimensionBound_holds : ConstantClassDimensionBound p := closedSurface_constantClassDimensionBound p (closedSurface_JN_holds p)
theorem closedSurface_multiplicityDrops : MultiplicityDrops p := th_Drop p (closedSurface_JN_holds p)
theorem familyContainsLevel_holds₂ : FamilyContainsLevel p := closedSurface_familyContainsLevel p (closedSurface_JN_holds p)

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois

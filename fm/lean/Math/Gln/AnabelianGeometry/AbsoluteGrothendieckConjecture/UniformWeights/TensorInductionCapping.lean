import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInduction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TateGroupBound.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.IndexPrimeSubgroups.TensorInduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.NormMap.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.DemushkinWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.DemushkinWeights.Conclusion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedUniformWeights.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.ClosedSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.HodgeTateJets.CycleJetsQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Assembly.Equivalences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.Tower.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Defs

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.T0
variable (p : ℕ) [Fact p.Prime]

theorem freeQuotientIsSurfaceGroup_holds₂ : FreeQuotientIsSurfaceGroup p := HasFoxDerivativePresentation.freeQuotientIsSurfaceGroup_holds p
theorem w98_Fox : Fox_Cut p := HasFoxDerivativePresentation.foxDerivativesOfRelator_holds p
theorem trivial_module_mem_thick_class_holds : Ten_Cut p := TensorInduction₃.trivial_module_mem_thick_class p
theorem w98_Sig : Sig_Cut p := TateGroupBound.tate_group_bound p
theorem familyAlmostInvariantElements_holds₂ : AuxiliaryStatement₂ p := Core.familyAlmostInvariantElements_of_tensor_induction p (w98_Fox p) (trivial_module_mem_thick_class_holds p) (w98_Sig p)
theorem w98_Nrm : Nrm_Cut p := NormMap₂.nr_main p
theorem w98_Core : Core_Cut p := Core.co_main p
theorem demushkin_surfaceQuotientGenus_holds₂ : DemushkinSurfaceQuotientGenus p := DemushkinWeights.surfaceQuotientGenus_holds p
theorem finalReductionOfTower_holds : FinalReductionOfTower p := DemushkinWeights.finalReductionOfTower_of_surfaceQuotientGenus p (demushkin_surfaceQuotientGenus_holds₂ p) (w98_Core p) (familyAlmostInvariantElements_holds₂ p) (w98_Nrm p)
theorem fullTowerIsCurveTower_holds : FullTowerIsCurveTower p :=
  finalReductionOfTower_holds p (WeightTowerSplitting.Sub.openSubgroupInheritsHypotheses_holds₂ p) (WeightTowerSplitting.Sub.weightSetSymmetric_holds p) (WeightTowerSplitting.SplittingTower₂.tw_Tow p (WeightTowerSplitting.Sub.openSubgroupInheritsHypotheses_holds₂ p) (WeightTowerSplitting.Sub.weightSetSymmetric_holds p))
theorem w98_CapQ : CappedQuotientExists p := CapQ.cappedQuotientExists_holds p
theorem w98_CapU : CappedGroupUniformWeights p := CapU.cappedGroupUniformWeights_holds p
theorem hodgeTateJetsPassToQuotients_holds : HodgeTateJetsPassToQuotients p := Jet.hodgeTateJets_pass_to_quotients p
theorem hodgeTateJetsPassToOpenSubgroups_holds : HodgeTateJetsPassToOpenSubgroups p := Jet.hodgeTateJets_pass_to_open_subgroups p
theorem hodgeTateJetsPassToClosedSubgroups_holds : HodgeTateJetsPassToClosedSubgroups p := Jet.hodgeTateJets_pass_to_closed_subgroups p
theorem conditionPassesToQuotients_metabelianJets : ConditionPassesToQuotients p (cM p) := Jet.metabelianJets_quotient p
theorem jet_condition_passesToOpenSubgroups : PassesToOpenSubgroups₂ p (cM p) := Jet.metabelianJets_openSubgroup p
theorem conditionPassesToQuotients_eigenbases : ConditionPassesToQuotients p (c1 p) := Jet.cycleJetCondition_passesToQuotients p
theorem w98_OR : PassesToOpenSubgroups₂ p (c1 p) := Jet.cycleJetCondition_passesToOpenSubgroups p
theorem metabelianJets_of_jets : ConditionImplies p (cJ p) (cM p) := Jet.ImpP_cJ_cM p
theorem eigenbases_of_metabelianJets : ConditionImplies p (cM p) (c1 p) := Jet.conditionImplies_metabelian_cycleJets p
theorem w98_InstM : ExistsInstanceWithCusps p (cM p) := UniformWeightsAssembly.as_inst p
theorem w98_InstO : ExistsInstanceWithCusps p (c1 p) := UniformWeightsAssembly.as_inst_imp p (eigenbases_of_metabelianJets p) (w98_InstM p)
theorem cappingOfWeightCondition_holds : CappingOfWeightCondition p := CapQ.cappingFromHodgeTateJets_holds p (w98_CapQ p) (w98_CapU p) (hodgeTateJetsPassToQuotients_holds p) (hodgeTateJetsPassToOpenSubgroups_holds p)
theorem weightConditionOfSenWeights_holds : WeightConditionOfSenWeights p := UniformWeightsAssembly.as_w p
theorem curveGroupOfWeightCondition_holds : CurveGroupOfWeightCondition p := UniformWeightsAssembly.curveGroupOfWeightCondition_of_capping p (cappingOfWeightCondition_holds p)
theorem weightCondition_of_theoremUnderCondition (J : ActionCondition₂ p) (hD : DemushkinAllQuotientsSurfaceGroups p) (hT : TheoremUnderCondition p J) : WcP p J :=
  UniformWeightsAssembly.WcP_of_TP_of_weightSetSymmetric p J (WeightTowerSplitting.Sub.weightSetSymmetric_holds p) (fullTowerIsCurveTower_holds p) hD hT
theorem senWeightsExist_of_allQuotientsSurfaceGroups (hT : ThickLeavesTheorem p) (hD : DemushkinAllQuotientsSurfaceGroups p) : WeightDetermination p :=
  weightCondition_of_theoremUnderCondition p (cJ p) hD fun H0 F _ _ _ _ _ _ ρ g a b s hH hJ => hT H0 F ρ g a b hH.1 hH.2.1 hH.2.2.1 s hH.2.2.2 hJ
theorem weightCondition_metabelianJets_of_noNegativeWeight (hT : TM.NoNegativeWeightOfMetabelianJets p) (hD : DemushkinAllQuotientsSurfaceGroups p) : WcP p (cM p) :=
  weightCondition_of_theoremUnderCondition p (cM p) hD fun H0 F _ _ _ _ _ _ ρ g a b s hH hJ =>
    hT H0 F ρ g a b hH.1 hH.2.1 hH.2.2.1 s hH.2.2.2 fun N h1 h2 => hJ N h2 h1
theorem capping_metabelianJets_of_weightCondition (hW : WcP p (cM p)) : CappingForCondition p (cM p) := UniformWeightsAssembly.cappingForCondition_of_passesToQuotients p _ (w98_CapU p) (conditionPassesToQuotients_metabelianJets p) (jet_condition_passesToOpenSubgroups p) hW
theorem capping_eigenbases_of_weightCondition (hW : WcP p (c1 p)) : CappingForCondition p (c1 p) := UniformWeightsAssembly.cappingForCondition_of_passesToQuotients p _ (w98_CapU p) (conditionPassesToQuotients_eigenbases p) (w98_OR p) hW
theorem w98_IffZ_of (hW : WcP p (cM p)) : IffZ p (cM p) := UniformWeightsAssembly.IffZ_of_CapP p (capping_metabelianJets_of_weightCondition p hW)
theorem w98_IffP1_of (hW : WcP p (cM p)) : LocalTheoremEquivalenceWithCusps p (cM p) := UniformWeightsAssembly.IffP1_of_CapP p (capping_metabelianJets_of_weightCondition p hW)

end AbsoluteGrothendieck.UniformWeights

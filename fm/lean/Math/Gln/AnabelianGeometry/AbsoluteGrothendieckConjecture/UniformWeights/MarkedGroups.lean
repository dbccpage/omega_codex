import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TensorInductionCapping
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TruncatedSeries.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MagnusCoordinates.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TwistedJets.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TwistedPolynomialFunctions.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.EigenformRestriction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MaximalLeafSemisimplicity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CorrectedOperator.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.EigenbasesOnLeaves.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.LeafConclusion.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.InertiaExtension.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.Assembly.Instances

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.T0
variable (p : ℕ) [Fact p.Prime]

theorem hodgeTateJetsOfTwist_holds : HodgeTateJetsOfTwist p := TwistedJets.j2_of p (TruncatedSeries.eigenvector_property p) (TruncatedSeries.diagonalizableSubRightMul_holds p) (MagnusCoordinates₂.eigenfunctionsAndDerivatives_holds p) (MagnusCoordinates₂.magnusCoord_log p)
theorem allMarkedOfWeightCondition_holds : AllMarkedOfWeightCondition p := TwistedJets.j2_all p (hodgeTateJetsOfTwist_holds p) (hodgeTateJetsPassToClosedSubgroups_holds p) (hodgeTateJetsPassToOpenSubgroups_holds p) (cappingOfWeightCondition_holds p)
theorem w98_OTw : TwP p (c1 p) := TwistedPolynomialFunctions.tw_one p
theorem conditionPassesToClosedSubgroups_eigenbases : ConditionPassesToClosedSubgroups p (c1 p) := EigenformRestriction.cycleJetCondition_passesToClosedSubgroups p (TwistedPolynomialFunctions.tw_ind p)
theorem liftMaximalLeafCycleJetsSemisimple_holds₂ : LiftMaximalLeafCycleJetsSemisimple p := LA.liftMaximalLeafCycleJetsSemisimple_holds p
theorem w98_LB : ExistsSemisimpleCorrection p := CorrectedOperator.lb_main p
theorem w98_LC : EigenbasesOnLinesAndPlanes p := LC.lc_main p
theorem localStepAtPlace_holds₂ : LocalStepStatement p := LeafWeights.localStepAtPlace_of_eigenbases p (WeightTowerSplitting.Sub.weightSetSymmetric_holds p) (liftMaximalLeafCycleJetsSemisimple_holds₂ p) (w98_LC p) (w98_LB p)
theorem theoremUnderCondition_eigenbases_of_noNegativeWeight (hT : TM.AuxiliaryGroupStatement p) : TheoremUnderCondition p (c1 p) := LeafWeights.theoremUnderCondition_cycleJets p (WeightTowerSplitting.Sub.weightSetSymmetric_holds p) (localStepAtPlace_holds₂ p) hT
theorem weightCondition_eigenbases_of_noNegativeWeight (hT : TM.AuxiliaryGroupStatement p) (hD : DemushkinAllQuotientsSurfaceGroups p) : WcP p (c1 p) := weightCondition_of_theoremUnderCondition p _ hD (theoremUnderCondition_eigenbases_of_noNegativeWeight p hT)
theorem allMarked_eigenbases_of_weightCondition (hW : WcP p (c1 p)) : AllP p (c1 p) :=
  UniformWeightsAssembly.allMarked_of_cappingForCondition p _ (conditionPassesToQuotients_eigenbases p) (w98_OR p) (w98_OTw p) (conditionPassesToClosedSubgroups_eigenbases p) (capping_eigenbases_of_weightCondition p hW)
theorem allMarked_metabelianJets_of_weightCondition (hW : WcP p (c1 p)) : AllP p (cM p) := UniformWeightsAssembly.as_imp_all p (eigenbases_of_metabelianJets p) (allMarked_eigenbases_of_weightCondition p hW)
theorem w98_IffW_of (hW : WcP p (c1 p)) : IffW p (cM p) := UniformWeightsAssembly.weight_equivalence_of_all_parts p (allMarked_metabelianJets_of_weightCondition p hW)
theorem IffW_c1_of_WcP (hW : WcP p (c1 p)) : IffW p (c1 p) := UniformWeightsAssembly.IffW_of_ImpP_of_AllP p (eigenbases_of_metabelianJets p) (allMarked_eigenbases_of_weightCondition p hW)
theorem IffN_cM_of_curveGroupIffCuspSection (hI : SmoothCurveNoNode.CurveGroupEquivalence p) (hW : WcP p (cM p)) : ConditionsIffGroupOfCurve p (cM p) :=
  UniformWeightsAssembly.IffN_of_ImpP_of_curveGroupIffCuspSection p (UniformWeightsAssembly.as_imp_refl p _) hI (capping_metabelianJets_of_weightCondition p hW)
theorem w98_IffNO_of (hI : SmoothCurveNoNode.CurveGroupEquivalence p) (hW : WcP p (c1 p)) : ConditionsIffGroupOfCurve p (c1 p) :=
  UniformWeightsAssembly.IffN_of_ImpP_of_curveGroupIffCuspSection p (eigenbases_of_metabelianJets p) hI (capping_eigenbases_of_weightCondition p hW)
theorem InstF_cM_of_existsCurveGroupWithCuspSection (hI : SmoothCurveNoNode.ExistsCurveGroupInstance p) : ExistsInstanceOfLocalHypotheses p (cM p) := UniformWeightsAssembly.as_instf p (UniformWeightsAssembly.as_imp_refl p _) hI
theorem InstF_c1_of_existsCurveGroupWithCuspSection (hI : SmoothCurveNoNode.ExistsCurveGroupInstance p) : ExistsInstanceOfLocalHypotheses p (c1 p) := UniformWeightsAssembly.as_instf p (eigenbases_of_metabelianJets p) hI
theorem extensionWeightsOfInertiaSection_holds : ExtensionWeightsOfInertiaSection p := InertiaExtension₂.inertiaExtension_holds p
theorem localTheoremMarkedExtension_metabelianJets_of_oneCusp (hE : CrossedProductExtension.NonsplitLocalTheoremAtLeastOneCusp p) (hW : WcP p (cM p)) : LocalTheoremMarkedExtension p (cM p) :=
  InertiaExtension₂.localTheoremMarkedExtension_of_capping p _ hE (capping_metabelianJets_of_weightCondition p hW)
theorem localTheoremMarkedExtension_eigenbases_of_oneCusp (hE : CrossedProductExtension.NonsplitLocalTheoremAtLeastOneCusp p) (hW : WcP p (c1 p)) : LocalTheoremMarkedExtension p (c1 p) :=
  InertiaExtension₂.localTheoremMarkedExtension_of_capping p _ hE (capping_eigenbases_of_weightCondition p hW)

end AbsoluteGrothendieck.UniformWeights

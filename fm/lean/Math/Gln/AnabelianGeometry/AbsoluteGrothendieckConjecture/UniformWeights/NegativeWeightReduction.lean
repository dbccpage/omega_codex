import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MarkedGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TreeAndVertexCurves

namespace AbsoluteGrothendieck.UniformWeights
open AbsoluteGrothendieck.T0
variable (p : ℕ) [Fact p.Prime]


theorem InstF_cM_holds : ExistsInstanceOfLocalHypotheses p (cM p) := InstF_cM_of_existsCurveGroupWithCuspSection p (SmoothCurveNoNode.existsCurveGroupWithCuspSection_holds p (MarkedGraphOfGroups.nodeGivesBranchPoint_holds₂ p))
theorem InstF_c1_holds : ExistsInstanceOfLocalHypotheses p (c1 p) := InstF_c1_of_existsCurveGroupWithCuspSection p (SmoothCurveNoNode.existsCurveGroupWithCuspSection_holds p (MarkedGraphOfGroups.nodeGivesBranchPoint_holds₂ p))
theorem theoremUnderCondition_eigenbases : TheoremUnderCondition p (c1 p) := theoremUnderCondition_eigenbases_of_noNegativeWeight p (TM.noNegativeWeightOfEigenbases_holds p)

variable (hD : DemushkinAllQuotientsSurfaceGroups p)
include hD
theorem senWeightsExist_holds : WeightDetermination p := senWeightsExist_of_allQuotientsSurfaceGroups p (t0_main p) hD
theorem weights_of_surface_quotients : WeightsZeroAndOne p := weightConditionOfSenWeights_holds p (senWeightsExist_holds p hD)
theorem quotientByCuspInertia_of_surface_quotients : QuotientByCuspInertia p := cappingOfWeightCondition_holds p (senWeightsExist_holds p hD)
theorem all_marked_of_surface_quotients : MarkedExtensionHasNodalDatum p := allMarkedOfWeightCondition_holds p (senWeightsExist_holds p hD)
theorem curveGroupOfHodgeTateJets_of_surface_quotients : CurveGroupOfHodgeTateJets p := curveGroupOfWeightCondition_holds p (senWeightsExist_holds p hD)

theorem weightCondition_eigenbases_of_surface_quotients : WcP p (c1 p) := weightCondition_eigenbases_of_noNegativeWeight p (TM.noNegativeWeightOfEigenbases_holds p) hD
theorem weightCondition_metabelianJets_of_surface_quotients : WcP p (cM p) := weightCondition_metabelianJets_of_noNegativeWeight p (TM.noNegativeWeightOfMetabelianJets_holds p) hD
theorem allMarked_eigenbases_of_surface_quotients : AllP p (c1 p) := allMarked_eigenbases_of_weightCondition p (weightCondition_eigenbases_of_surface_quotients p hD)
theorem allMarked_metabelianJets_of_surface_quotients : AllP p (cM p) := allMarked_metabelianJets_of_weightCondition p (weightCondition_eigenbases_of_surface_quotients p hD)
theorem iff_weights_metabelian_of_surface_quotients : IffW p (cM p) := w98_IffW_of p (weightCondition_eigenbases_of_surface_quotients p hD)
theorem iff_weights_cycles_of_surface_quotients : IffW p (c1 p) := IffW_c1_of_WcP p (weightCondition_eigenbases_of_surface_quotients p hD)
theorem ofSurfaceQuotients_IffP1 : LocalTheoremEquivalenceWithCusps p (cM p) := w98_IffP1_of p (weightCondition_metabelianJets_of_surface_quotients p hD)
theorem iff_metabelian_of_surface_quotients : ConditionsIffGroupOfCurve p (cM p) := IffN_cM_of_curveGroupIffCuspSection p (SmoothCurveNoNode.curveGroupIffCuspSection_holds p (MarkedGraphOfGroups.nodeGivesBranchPoint_holds₂ p)) (weightCondition_metabelianJets_of_surface_quotients p hD)
theorem ofSurfaceQuotients_IffNO : ConditionsIffGroupOfCurve p (c1 p) := w98_IffNO_of p (SmoothCurveNoNode.curveGroupIffCuspSection_holds p (MarkedGraphOfGroups.nodeGivesBranchPoint_holds₂ p)) (weightCondition_eigenbases_of_surface_quotients p hD)
theorem local_extension_metabelian_of_surface_quotients : LocalTheoremMarkedExtension p (cM p) := localTheoremMarkedExtension_metabelianJets_of_oneCusp p (CrossedProductExtension.localTheoremOneCusp_holds₂ p) (weightCondition_metabelianJets_of_surface_quotients p hD)
theorem local_extension_cycles_of_surface_quotients : LocalTheoremMarkedExtension p (c1 p) := localTheoremMarkedExtension_eigenbases_of_oneCusp p (CrossedProductExtension.localTheoremOneCusp_holds₂ p) (weightCondition_eigenbases_of_surface_quotients p hD)

end AbsoluteGrothendieck.UniformWeights

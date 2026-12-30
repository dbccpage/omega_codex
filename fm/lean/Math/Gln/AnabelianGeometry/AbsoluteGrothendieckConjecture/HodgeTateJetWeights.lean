import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.SurfaceGroupQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.NegativeWeightReduction

namespace AbsoluteGrothendieck.HodgeTateJetWeights
variable (p : ℕ) [Fact p.Prime]

theorem demushkin_allQuotientsSurfaceGroups_holds : UniformWeights.DemushkinAllQuotientsSurfaceGroups p := WeightTowerSplitting.demushkin_allQuotientsSurfaceGroups_of_freeQuotient p (UniformWeights.freeQuotientIsSurfaceGroup_holds₂ p)
theorem senWeightsExist_holds₂ : UniformWeights.WeightDetermination p := UniformWeights.senWeightsExist_holds p (demushkin_allQuotientsSurfaceGroups_holds p)
theorem jetWeights_W : T0.WeightsZeroAndOne p := UniformWeights.weights_of_surface_quotients p (demushkin_allQuotientsSurfaceGroups_holds p)
theorem quotientByCuspInertia_holds₂ : UniformWeights.QuotientByCuspInertia p := UniformWeights.quotientByCuspInertia_of_surface_quotients p (demushkin_allQuotientsSurfaceGroups_holds p)
theorem markedExtensionHasNodalDatum_holds₃ : UniformWeights.MarkedExtensionHasNodalDatum p := UniformWeights.all_marked_of_surface_quotients p (demushkin_allQuotientsSurfaceGroups_holds p)
theorem curveGroupOfHodgeTateJets_holds : UniformWeights.CurveGroupOfHodgeTateJets p := UniformWeights.curveGroupOfHodgeTateJets_of_surface_quotients p (demushkin_allQuotientsSurfaceGroups_holds p)
theorem weightCondition_eigenbases : UniformWeights.WcP p (UniformWeights.c1 p) := UniformWeights.weightCondition_eigenbases_of_surface_quotients p (demushkin_allQuotientsSurfaceGroups_holds p)
theorem weightCondition_metabelianJets : UniformWeights.WcP p (UniformWeights.cM p) := UniformWeights.weightCondition_metabelianJets_of_surface_quotients p (demushkin_allQuotientsSurfaceGroups_holds p)
theorem allMarked_eigenbases : UniformWeights.AllP p (UniformWeights.c1 p) := UniformWeights.allMarked_eigenbases_of_surface_quotients p (demushkin_allQuotientsSurfaceGroups_holds p)
theorem allMarked_metabelianJets : UniformWeights.AllP p (UniformWeights.cM p) := UniformWeights.allMarked_metabelianJets_of_surface_quotients p (demushkin_allQuotientsSurfaceGroups_holds p)
theorem jetWeights_iffWeightsMetabelian : UniformWeights.IffW p (UniformWeights.cM p) := UniformWeights.iff_weights_metabelian_of_surface_quotients p (demushkin_allQuotientsSurfaceGroups_holds p)
theorem iffW_c1_holds : UniformWeights.IffW p (UniformWeights.c1 p) := UniformWeights.iff_weights_cycles_of_surface_quotients p (demushkin_allQuotientsSurfaceGroups_holds p)
theorem jetWeights_IffP1 : UniformWeights.LocalTheoremEquivalenceWithCusps p (UniformWeights.cM p) := UniformWeights.ofSurfaceQuotients_IffP1 p (demushkin_allQuotientsSurfaceGroups_holds p)
theorem iffN_cM_holds : UniformWeights.ConditionsIffGroupOfCurve p (UniformWeights.cM p) := UniformWeights.iff_metabelian_of_surface_quotients p (demushkin_allQuotientsSurfaceGroups_holds p)
theorem jetWeights_IffNO : UniformWeights.ConditionsIffGroupOfCurve p (UniformWeights.c1 p) := UniformWeights.ofSurfaceQuotients_IffNO p (demushkin_allQuotientsSurfaceGroups_holds p)
theorem localTheoremMarkedExtension_metabelianJets : UniformWeights.LocalTheoremMarkedExtension p (UniformWeights.cM p) := UniformWeights.local_extension_metabelian_of_surface_quotients p (demushkin_allQuotientsSurfaceGroups_holds p)
theorem localTheoremMarkedExtension_eigenbases : UniformWeights.LocalTheoremMarkedExtension p (UniformWeights.c1 p) := UniformWeights.local_extension_cycles_of_surface_quotients p (demushkin_allQuotientsSurfaceGroups_holds p)
theorem instF_cM_holds₂ : UniformWeights.ExistsInstanceOfLocalHypotheses p (UniformWeights.cM p) := UniformWeights.InstF_cM_holds p
theorem instF_c1_holds₂ : UniformWeights.ExistsInstanceOfLocalHypotheses p (UniformWeights.c1 p) := UniformWeights.InstF_c1_holds p

end AbsoluteGrothendieck.HodgeTateJetWeights

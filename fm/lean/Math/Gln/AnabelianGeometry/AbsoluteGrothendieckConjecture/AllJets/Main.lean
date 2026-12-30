import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.AuxiliaryTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FiniteOrderOperators.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.CommutatorFunctionals.AnalyticBounds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.DepthFour.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.JetExtension.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.Main

namespace AbsoluteGrothendieck.DepthThreeToAllJets
variable (p : ℕ) [Fact p.Prime]

theorem highVanishingOperatorZero_holds : HighVanishingOperatorZero p := by apply FiniteOrderOperators.highVanishingOperatorZero_of_relatorKillerIsCurl; exacts [relatorKillerIsCurl_holds p, CommutatorFunctionals.analyticBounds_of_lowDegreeFormRelations p lowDegreeFormRelations_holds]
theorem vanishingOperatorIsForm_holds : VanishingOperatorIsForm p := by apply FiniteOrderOperators.vanishingOperatorIsForm_of_relatorKillerIsCurl; exacts [relatorKillerIsCurl_holds p, CommutatorFunctionals.analyticBounds_of_lowDegreeFormRelations p lowDegreeFormRelations_holds]
theorem depthFour_holds : DepthFourInner p := DepthFour.depthFour_of_nilpotentPartIsDerivation p allJets_semisimplePartExists_holds (senOperatorWeightFacts_holds p) (generatorsExist_holds₂ p) (leadingFormRealization_holds₂ p) (nilpotentPartIsDerivation_holds p)
theorem allJetsFromDepthThree_holds : AllJetsFromDepthThree p :=
  allJetsFromDepthThree_of_filtrationToAllJets p (generatorsExist_holds₂ p) (directionExistsInnerModSquare_holds p) (depthThreeToAllJets_HP p) (descentFromSubgroup_holds p) (squarefreeAnnihilatorOnKernel_holds p) (vanishingOnLevels_holds p) (twoOperatorsOfFiniteOrder_holds p) (highVanishingOperatorZero_holds p)
    (vanishingOperatorIsForm_holds p) (degreeTwoFormVanishes_holds p) (degreeThreeFormVanishes_holds p) (depthFour_holds p) (filtrationToAllJets_holds p)
theorem allJets_JT_holds : JetExtensionToWholeModule p := by apply JetExtension.jetExtensionToWholeModule_holds
theorem allJets_JM_holds : JetNilpotentPartFormula p := allJets_JT_holds p (allJets_JS_holds p)
theorem oneCuspSectionProperties_holds : ClosedSurfaceClasses.L0.ClosedGroupStatement p :=
  functionsToModulesAssembly_holds₂ p (coordinatesExist_holds₂ p) (senExponentialVectorsSpan_holds p) (freeJetWeightsIntegral_holds₂ p) (allJets_JM_holds p) (allJetsFromDepthThree_holds p) (InnerNilpotentPart.depthThreeInnerOfUniform_holds p)

end AbsoluteGrothendieck.DepthThreeToAllJets

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.ClassesAndPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.TwistedJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.TwistedPureWeightVectors

namespace AbsoluteGrothendieck.W71
open AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem twistedJets_holds₂ : ThetaOnTwistedJets p := Sn.twistedJets_holds
theorem thetaEigenvalueOnSigma_holds : EigenvectorStatement p := Ch.thetaEigenvalueOnSigma_of_twistedJets (restrictionToSigmaRingHom_holds p) (twistedJets_holds₂ p)
theorem twistedActionsDiscIdentity_holds : TwistedActionsDiscIdentity p := Ch.twistedActionsDiscIdentity_of_jets (thetaEigenvalueOnJets_holds p) (twistedJets_holds₂ p)
theorem twistedActionsComparison_holds : SecAuxiliaryStatement p := Ch.twistedActionsComparison_of_discIdentity (restrictionToSigmaRingHom_holds p) (twistedActionsDiscIdentity_holds p)
theorem rankAdditivity_holds : RankAdditivity p := Ch.rankAdditivity_of_splitting (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (freeModuleSplittingOnSigma_holds p) (thetaEigenvalueOnSigma_holds p) (SenSplittingMarkedGroup.senCommutesEquivariantMap_holds p)

end AbsoluteGrothendieck.W71

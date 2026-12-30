import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.FunctionsAndSplittings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.RestrictionSplitting.FreeModuleSplitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.PointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.RankAdditivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SectionToBlock.Solution

namespace AbsoluteGrothendieck.W71
open AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem freeModuleSplittingOnSigma_holds : FreeModuleSplittingOnSigma p := Ti.freeModuleSplittingOnSigma_of_leafExists (leafExists_holds₂ p) (leafBaseOverGaussField_holds₂ p) (discFunctionProperties_holds₃ p)
theorem classesOfPoint_holds₂ : ClassesOfPoint p :=
  Ch.classesOfPoint_of_descent₂ (w71_Ex p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (freeModuleSplittingOnSigma_holds p) (splittingProperty_holds p) (equivariantMapCommutesWithTheta_holds p) (restrictionEquivariance_holds p) (denseArithmeticFormsExist_holds p) (etaExistsUnique_holds₂ p)
    (etaBoundByIndex_holds p) GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ GaussFieldAbelConverse.axFixedFieldsTwistedInvariants_holds₂ GaussFieldAbelConverse.etaFormProperties_holds₂ GaussFieldAbelConverse.descentTheorem_holds₄ GaussFieldAbelConverse.eigenvectorSumsEqKernel_holds₂
theorem sectionGivesBlock_holds : GenusZeroSectionGivesBlock p :=
  Pn.section_gives_block_of_eigensectionInKernelExists (etaExistsUnique_holds₂ p) (classesOfPoint_holds₂ p) (Ch.point_eigensection_of_higgsComponentsHolomorphic (w71_Ex p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (classesOfPoint_holds₂ p) (restrictionEquivariance_holds p)
    (etaExistsUnique_holds₂ p) GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ (higgsComponentsHolomorphic_holds p) (pureWeightJetsOnSigma_holds p) (w71_Cont p))

end AbsoluteGrothendieck.W71

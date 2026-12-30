import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.PointMapFoxDerivatives
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.ClassesOfPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.EigensectionOfPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.FoxMatrixSurjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.PairingSenOperatorDuality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.WeightOneFormsSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.PointsAndTransports.SectionGivesBlock

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
variable (p : ℕ) [Fact p.Prime]

theorem freeModule_existence : MarkedGroupDataExist p := Ex.ex_main p (Gf.isCompatibleRootsOfUnity_eps p) (Gf.nonempty_gaussField p)

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71
end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
variable (p : ℕ) [Fact p.Prime]

theorem freeModule_classesOfPoint : ClassesOfPoint p :=
  Ch.classesOfPoint_of_descent (freeModule_existence p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (freeModuleSplittingOnSigma_holds p) (splittingProperty_holds p) (equivariantMapCommutesWithTheta_holds p) (restrictionEquivariance_holds p) (denseArithmeticFormsExist_holds p) (etaExistsUnique_holds₂ p)
    (etaBoundByIndex_holds p) GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ GaussFieldAbelConverse.axFixedFieldsTwistedInvariants_holds₂ GaussFieldAbelConverse.etaFormProperties_holds₂ GaussFieldAbelConverse.descentTheorem_holds₄ GaussFieldAbelConverse.eigenvectorSumsEqKernel_holds₂
theorem section_gives_block : MarkedSectionGivesBlock p :=
  Pn.section_gives_block_of_eigensection (etaExistsUnique_holds₂ p) (freeModule_classesOfPoint p) (Ch.kernelEigensectionExists_of_jets (freeModule_existence p) (discFunctionProperties_holds₃ p) (restrictionToSigmaRingHom_holds p) (freeModule_classesOfPoint p) (restrictionEquivariance_holds p)
    (etaExistsUnique_holds₂ p) GaussFieldAbelConverse.restrictionToOpenSubgroup_holds₂ (higgsComponentsHolomorphic_holds p) (pureWeightJetsOnSigma_holds p) (w71_Cont p))

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71
end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0
variable (p : ℕ) [Fact p.Prime]

theorem freeModule_dualityThetaCompatibility : DualityThetaCompatibility p := Du.dualityThetaCompatibility_of_jets ProPSurfaceGroupDuality.openSubgroupFormulation_holds₃ ProPSurfaceGroupDuality.leafBaseOverGaussField_holds (ProPSurfaceGroupDuality.cuspGroupConditionsImply_holds p) (ProPSurfaceGroupDuality.surfaceDuality_naturality p)
  (ProPSurfaceGroupDuality.coefficientProperties_holds p) (thetaEigenvalueOnJets_holds p) (functionJetsEigenvalue_holds p) (equivariantMapCommutesWithTheta_holds p)

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71
end

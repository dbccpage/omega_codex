import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.MinorBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.ValueAtZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.KernelDimensionAtZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.Idempotent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.ProjectorRank
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.JetDetermination
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.KernelDimensionTorsion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.MinorsTateAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EvaluationOfMinors

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.K

variable (p : ℕ) [Fact p.Prime]

theorem foxDerivProjectionVanishing_of_cusp_relations_and_minors (hF : projSandwichZeroOfMinors) (hCA : foxDerivativeEigenvector p) (hCB : eigenvectorLogDerivationEq p)
    (hCC : logDerivationVanishesAtTorsion p) (hD3 : minorsVanishOfKerRank) (hDM : firstOrderMinorIdentityOfKerRank) (hE : divisionAtTorsionPoints p)
    (hK : augmentationBoundAtTorsionPoints p) : foxDerivProjectionVanishing p :=
  Core_of_pieces p (senProjIdempotent_holds p) (Proj2_of p (senProjIdempotent_holds p) hCA hCB) (senJetIndependence_holds p) hF
    (torsionPointKernelRank_holds p) idempotentKernelRank_holds (oneSubSenMatrixAtZero_holds p) (minorsTateGaussBound_holds p) (evalCommutesWithMinors_holds p) hCA hCB hCC
    (cuspRelationsOfParts_holds p) (firstOrderMinorBoundOfParts_holds p) hD3 hDM hE hK

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core

import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionRationality.FromParts
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionRationality.BoundedDegree
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionRationality.SecondClause

noncomputable section

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem jacobianGaloisAuxiliaryB_of_compatibleSystem (hS3 : S3) (hPs : ThetaFunctionFourthStatement) (hS0d : S0d) (hS0b : S0b) (hDv : Dv) (hC0 : C0) (hQz : QuadraticProductRelation)
    (hNm : ZarhinThetaJacobians.NormalisedThetaValuesBounded) (hSv : ZarhinThetaJacobians.Sv) (hQq : ZarhinThetaJacobians.Qq) (hNc : BoundedElementsStatement₂) : JacobianGaloisAuxiliaryB :=
  tf_of_parts algebraicElementsBoundedDegree_holds (valuationBoundedQuotients_of_nc hNc) hS3 hPs hS0d hS0b hDv hC0 hQz hNm hSv hQq

end PadicSections.G.Mv

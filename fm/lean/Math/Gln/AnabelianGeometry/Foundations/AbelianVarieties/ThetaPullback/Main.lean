import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.Reduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.Part02
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.Separation
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.CoveringRationality

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem thetaPullback_of (hS3 : S3) (hPs : ThetaFunctionFourthStatement) (hS0d : S0d) (hS0b : S0b) (hDv : Dv) (hC0 : C0) (hQz : QuadraticProductRelation) :
    JacobianGaloisActionStatementA :=
  rs_of_thetaSectionsSeparateJacobian (thetaSectionsSeparateJacobian_holds hS3 hPs hS0d hDv hC0) (sectionRatiosReduce_holds hS0b hC0)
    (thetaRatiosStableUpToConstant_of_separate (thetaSectionsSeparateJacobian_holds hS3 hPs hS0d hDv hC0) hS0b hC0 hQz) hDv hC0

end PadicSections.G.Mv

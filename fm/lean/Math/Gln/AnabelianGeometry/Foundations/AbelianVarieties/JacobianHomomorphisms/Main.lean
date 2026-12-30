import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianHomomorphisms.Reduction
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianHomomorphisms.TateApproximation
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianHomomorphisms.Correspondence

noncomputable section

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem jacobianHomomorphismExistence_of_parts (hBase : PadicSections.V.CurveBasicProperties.{0}) (hHw : FunctionFieldRiemannHurwitz) (hGnB : GnB) (hMdE : MdE) (hJac : Jac)
    (hEx2 : CurveMapExistence) (hTp : JacobianGaloisActionStatementB) (hCg : ZarhinThetaJacobians.CorrespondenceKeepsDegreeZero) (hBI : TateMapOnPicard) (hMX : MX) (hTlE : ZarhinThetaJacobians.ExistsTorsionBasisWithWeilPairing) (hMx1 : ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices)
    (hZK : ZarhinThetaJacobians.ZarhinJacobianStatement) (hPuE : ZarhinThetaJacobians.PuE) (hPhE : ZarhinThetaJacobians.PhE) (hB1 : B1) : JacobianHomomorphismExistence :=
  jacobianHomomorphismExistence_of_approximable (PadicSections.G.TateMatrixClassEquality.tateMatrixApproximable_of (PadicSections.G.DivisorDegreeMapDomain.cR1_of hBase hHw hGnB hMdE hJac hEx2 hTp hCg)
    hBI hMX hTlE hMx1 hZK hPuE hPhE hB1) PadicSections.G.HomClosureProperties.homClosedUnderOperations_holds

end PadicSections.G.Mv

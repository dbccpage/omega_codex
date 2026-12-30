import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.RationalTateSpace
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.HeightStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.HeightPart04
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.GaloisPart01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.ZeroSetInvariance
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.HomSubgroup
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.IntegralityByNorm
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.HeightPart01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.HeightPart03
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.HeightPart02

noncomputable section

namespace PadicSections.G.Mv

theorem annihilatorProperty_of (hNo : JacobianGaloisConjunction) (hId0 : EndomorphismIdempotentProperty) (hDl : CurveBaseChangeStatement) (hBc : JacobianBaseChange₂) (hRk : PadicSections.G.ZarhinThetaJacobians.HomFinitelyGeneratedIntegral) (hMx1 : PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices)
    (hHn : PadicSections.G.ZarhinThetaJacobians.AdjointClosedUnderOperations) (hHt : PadicSections.G.ZarhinThetaJacobians.HeightStatement) (hPl : PadicSections.G.ZarhinThetaJacobians.ParallelogramBiadditivity) (hDv : PadicSections.G.ThetaVarieties.Dv) : AnnihilatorProperty :=
  PadicSections.G.AnnihilatorStatement.an_of_anG_anH
    (PadicSections.G.RationalTateSpace.anG_skel (PadicSections.G.GaloisPart01.anA hNo) (PadicSections.G.SectionZeroSetInvariance.anB hDl) PadicSections.G.IntegralOfNorm.anC
      (PadicSections.G.HomSubgroup₂.anE hRk hMx1) hId0 hHn)
    (PadicSections.G.ClassesOverSubfield.anH_skel (PadicSections.G.GenericEigenpointProof.genericEigenpoint_of_no hNo) (PadicSections.G.IsotropicFormProof.integralFormIsotropicPoints_of_bc_ht_pl hBc hHt hPl)
      (PadicSections.G.ApproximationDivisibleProof.adicApproximationDivisible_of_no hNo) PadicSections.G.HeightPart04.gramMatrixSingular_holds hDv)

end PadicSections.G.Mv

import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisCommutant.Part02
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisCommutant.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.IntegralityByNorm

noncomputable section

namespace PadicSections.G.Mv

theorem jacobianGaloisAuxiliaryC_of_endomorphismIdempotent (hId0 : EndomorphismIdempotentProperty) (hEo : JacobianGaloisAuxiliaryA) (hTf : JacobianGaloisAuxiliaryB) (hMx1 : PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) (hGs : PadicSections.G.ZarhinThetaJacobians.AutomorphismMatrixIsSimilitude)
    (hDv : PadicSections.G.ThetaVarieties.Dv) : JacobianGaloisAuxiliaryC :=
  PadicSections.G.Statements₂.galoisCommutant_of_clauses (PadicSections.G.GaloisCommutantPart02.fxM PadicSections.G.IntegralOfNorm.anC) hId0
    (PadicSections.G.FinitelyGeneratedSup.fxC hEo hMx1) PadicSections.G.GaloisCommutantPart01.fxG hGs hTf hDv

end PadicSections.G.Mv

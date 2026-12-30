import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.Statements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.LargeNormVectors
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.VanishingCombination

noncomputable section

namespace PadicSections.G.Mv

theorem torsionDensity_of_premises (hBo : TorsionCosetCoverProperty) (hAn : AnnihilatorProperty) (hNo : JacobianGaloisConjunction) (hRk : PadicSections.G.ZarhinThetaJacobians.HomFinitelyGeneratedIntegral) (hTlE : PadicSections.G.ZarhinThetaJacobians.ExistsTorsionBasisWithWeilPairing)
    (hMx1 : PadicSections.G.ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices) : Gdn :=
  PadicSections.G.MatrixVanishingStatements.gdn_of_homVanish_nonzeroMatrixIntegralRow (PadicSections.G.HomMatrixVanishing.homVanishOfMatrixCombination_of_rk hRk) PadicSections.G.PrimePowerNormBound.nonzeroMatrixIntegralRow_holds hBo hAn hNo hTlE hMx1

end PadicSections.G.Mv

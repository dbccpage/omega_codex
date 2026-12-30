import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.Curves
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.FiniteExtension
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.PicardTorsion
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.GeneratingCurves
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.LinearCombination
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.GenusZero
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.Main

noncomputable section

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem thetaCorrespondenceImplication_holds : ZarhinCorrespondenceImplication := fun hJac hGx hJG hTlE hZT hRk hCo hMx1 _hGs hCg _hPuE _hPhE hDv hPc _hXs _hAc =>
  zarhinJacobianStatement_of_zarhinForCurves existsUniversalDomain_holds zKOfGenEx_holds zKOfGen0_holds
    (zarhinForCurves_of universalDomainFiniteExtension_holds zKOfFg_holds zKOfRes_holds (picPrimaryEqJacobianPrimary_of hPc hDv)
      (PadicSections.G.JacobianGeneratorsExistence.zKOfGc_of PadicSections.G.ThetaVarieties.genericValuesStatement_holds hJG) (zKOfLin_of hTlE hMx1 hZT hRk) hJac hCo hCg) hGx

end PadicSections.G.ZarhinThetaJacobians

import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.Curves.LocalPowerRoots.Main
namespace PadicSections.G.LocalCurveModels
theorem modelExistenceStatement_of_hypotheses
    (hDm : PadicSections.G.LocalCurveModels.GaussModelUnitStatement)
    (hM0 : PadicSections.G.LocalCurveModels.M0)
    (hM2 : PadicSections.G.LocalCurveModels.M2)
    (hM5 : PadicSections.G.LocalCurveModels.M5)
    (picTorsionFiniteCharZeroOrFinite_holds : PadicSections.V.PicTorsionFiniteCharZeroOrAlgOverFinite) :
    PadicSections.G.LocalCurveModels.ModelExistenceStatement := by
  exact PadicSections.G.LocalCurveModels.modelExistence_of_picTorsionFinite hDm hM0 hM2 hM5 picTorsionFiniteCharZeroOrFinite_holds
end PadicSections.G.LocalCurveModels

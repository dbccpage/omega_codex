import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.Statements.Models.OrdersOnModels
import Gln.AnabelianGeometry.Foundations.Curves.SimpleZeroFunction.DiscCriterion
namespace PadicSections.G.LocalCurveModels
theorem LtJ_R_of
    (hM0 : PadicSections.G.LocalCurveModels.M0)
    (hM1 : PadicSections.G.LocalCurveModels.M1)
    (hM2 : PadicSections.G.LocalCurveModels.M2)
    (hCn : PadicSections.G.LocalCurveModels.ModelConstantsStatement)
    (hDm : PadicSections.G.LocalCurveModels.GaussModelUnitStatement)
    (hLtL_SqT_P : PadicSections.G.LocalCurveModels.GaloisFixedSimpleZeroExists) :
    PadicSections.G.LocalCurveModels.GaussModelSubfieldStatementA := by
  exact PadicSections.G.LocalCurveModels.Sq_of hM0 hM1 hM2 hCn hDm hLtL_SqT_P
end PadicSections.G.LocalCurveModels

import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.Separability
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.GenericPointCriterion
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.Part03
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.Part04

noncomputable section

namespace PadicSections.G.ThetaVarieties

namespace ReductionToDimensionBound

theorem of_p13 (hPs : ThetaFunctionFourthStatement) (hS0a : S0a) (hS0b : S0b) (h13 : Statements₆.ThetaProductThirteenthClause) : ThetaProductStatement :=
  Statements₆.glue ThetaProductPart01.p5b ThetaProductPart01.p5h ThetaProductGenericPoints.p6c
    (ThetaProductPart02.p6d_of (ThetaProductPart03.thetaProductClause_of_Ps_S0a hPs hS0a)) (ThetaProductPart04.p10 hS0a hS0b) ThetaProductSeparability.p12 h13

end ReductionToDimensionBound

end PadicSections.G.ThetaVarieties

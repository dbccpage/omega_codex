import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.ReductionToDimensionBound
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.DimensionBound

noncomputable section

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductStructure

theorem thetaProductStatement_of_fourth (hPs : ThetaFunctionFourthStatement) (hS0a : S0a) (hS0b : S0b) : ThetaProductStatement :=
  ReductionToDimensionBound.of_p13 hPs hS0a hS0b (ThetaProductSectionBound.p13 hS0a hS0b)

end ThetaProductStructure

end PadicSections.G.ThetaVarieties

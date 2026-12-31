import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.LocalDivisorClasses.ValuesFromUniformizers
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.UniformizerExistence

namespace PadicSections
namespace V

universe u

theorem Sec4IsoVal2_val (hd : PlacesHaveDegreeOne.{u}) : FunctionValueNeZeroOffDivisor.{u} :=
  Sec4IsoVal_val hd Sec4RUnifB_unif

end V
end PadicSections

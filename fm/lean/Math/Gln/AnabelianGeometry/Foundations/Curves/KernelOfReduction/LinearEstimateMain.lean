import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RegularReduction
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RegularReductionFromUnits
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.ClassRepresentation
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscProductStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.NormalisationStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Statements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimateStatement
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.LinearEstimate
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscLemmas
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.DiscProductValuations
import Gln.AnabelianGeometry.Foundations.Curves.KernelOfReduction.Normalisation

namespace PadicSections
namespace G
namespace V

open PadicSections.V

theorem reductionKernelLinearEstimate_of_reduction (hB : CurveBasicProperties.{0}) (hPl : Api_RedPlace5G.{0}) (hUn : Api_RedUnit5G.{0})
    (hD5 : Api_Disc5G.{0}) (hDim : K.RCore0_DimRed.{0}) : ReductionKernelLinearEstAlgClosed :=
  reductionKernelLinearEstimate_of_discProducts hUn hB hD5 (optimalConstantMultiple_of_dimReduction hDim) (discProductValuations_of_parameterShift (discParameterShiftIsUniformizer_of_reduction hB hPl hUn hD5) hD5)
    (discProductNormalization_of_reductionOfUnits hUn hB)

end V
end G
end PadicSections

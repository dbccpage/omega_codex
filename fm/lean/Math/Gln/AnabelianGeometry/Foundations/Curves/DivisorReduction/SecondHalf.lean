import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.SecondHalfReduction
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.Equivariance
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.MonicChart
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.DegreeBound
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.Part01
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
theorem divisorReductionKernel_of_modelConstants (hM2 : M2) (hM3 : M3) (hM6 : M6) (hCn : ModelConstantsStatement) : DivisorReductionKernel :=
  divisorReductionKernel_of_parts (kernelReducedFunction_of hM2)
    (kernelFunctionLift_of (badPlacesInMonicChart_of hM2) sectionWithPrescribedZeros_holds hM2 hM3 hM6 hCn) (kernelGoodDiscDegree_of hM2)
end PadicSections.G.LocalCurveModels

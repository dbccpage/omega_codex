import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.InducedMap
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.Relations
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.SecondHalf

namespace PadicSections.G.LocalCurveModels

theorem reductionOfClasses_of_noDefect (hND : NoDefect₂) (h2 : M2) (h3 : M3) (h4 : M4) (h6 : M6) (hCn : ModelConstantsStatement) : ReductionOfClasses :=
  reductionOfClasses_of_relations_of_kernel h2 (principalReducesToPrincipal_holds hND h2 h4 hCn) (divisorReductionKernel_of_modelConstants h2 h3 h6 hCn)

end PadicSections.G.LocalCurveModels

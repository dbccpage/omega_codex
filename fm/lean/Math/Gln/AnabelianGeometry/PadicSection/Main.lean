import Gln.AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistenceFunctionFields
import Gln.AnabelianGeometry.PadicSection.Composition
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Main
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.RiemannRoch
import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.Main
import Gln.AnabelianGeometry.PadicSection.Excision.Main
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Main
import Gln.AnabelianGeometry.PadicSection.Index.Main
import Gln.AnabelianGeometry.PadicSection.RationalPoint.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection

theorem goodReductionForm : GoodReductionForm :=
  goodReductionForm_of_steps resolutionStep excisionStep
    (middleConvolutionStep Convolution.riemannRoch Convolution.canonicalDegree
      AnabelianReciprocityLaw.section_riemannExistence)
    lichtenbaumStep stixStep countStep pointStep

end MainClauses.AnabelianReciprocity.PadicSection

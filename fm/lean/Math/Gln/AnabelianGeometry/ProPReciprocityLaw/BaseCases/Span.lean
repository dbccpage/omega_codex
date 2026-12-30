import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Span.Tensors
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Seeds

theorem spanStep : SpanStep := Span.spanStep_of_slow PeriodBoundSiegelFamilies.slow

end MainClauses.AnabelianReciprocity.ProP.Seeds

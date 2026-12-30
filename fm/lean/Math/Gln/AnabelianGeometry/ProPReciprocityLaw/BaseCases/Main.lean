import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Forms.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Forms.Hasse
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Place
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Density.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Symmetry.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Theta.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Transport.Main
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Span
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Discs.Classes

set_option autoImplicit false

open MumfordTateTateForms.LG.LevelRing

namespace MainClauses.AnabelianReciprocity.ProP.Seeds

theorem transports_span : DenStmt :=
  spanStep placeStep (symmetryStep formsStep stabilizerStep hasseStep) densityStep
    (levelStep formsStep) (curveStep formsStep) (transportStep formsStep)

theorem seed : Seed := seedJoin_of (classStatement_of_moebius_of_velu PeriodBoundSiegelFamilies.fld) PeriodBoundSiegelFamilies.head2.2.2.2 transports_span

end MainClauses.AnabelianReciprocity.ProP.Seeds

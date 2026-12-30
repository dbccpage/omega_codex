import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.Zero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.Constants
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.DifferenceQuotient
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.TaylorExpansion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.DivisibilityByConstants
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.ReductionOfExpansion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.ValueAtPoint
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ResidueDisc.PointOfUniformizerValue

noncomputable section

namespace PadicSections
namespace K

open B V

theorem RDisc5_main (hRP : Api_RedPlace5.{0}) (hRU : Api_RedUnit5.{0}) : ResidueDiscExpansionRankOne.{0} :=
  RDiscCut_main hRP (RDiscZero_main hRU) RDiscConst_main (RDiscQuot_main (RDiscZero_main hRU))
    RDiscExp_main (RDiscC2_main (RDiscZero_main hRU) RDiscConst_main) RDiscC3_main
    (RDiscC4_main (RDiscZero_main hRU)) (RDiscC5_main (RDiscZero_main hRU))

end K
end PadicSections

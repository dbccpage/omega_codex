import Gln.AnabelianGeometry.Foundations.Curves.PointSplitting.Main
import Gln.AnabelianGeometry.Foundations.TraceFormula.TraceDifference.ResidueFieldStatement
import Gln.AnabelianGeometry.Foundations.TraceFormula.TraceDifference.ResidueFieldDescent
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.Main
import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.Completeness

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

theorem traceFormulaDifference_holds : TraceFormulaDifference := traceFormulaDifference_of_split PtSplit_holds residueCardDescent_holds R1_holds R1c_holds

end Hzk
end G
end PadicSections

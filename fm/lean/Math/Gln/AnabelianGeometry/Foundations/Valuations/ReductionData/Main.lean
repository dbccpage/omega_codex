import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.Existence
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.Incomparability
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.ChineseRemainder

noncomputable section

namespace PadicSections
namespace G

theorem GrdDataExFund_holds : GaussFundamentalInequality :=
  grdDataExFund_of GrdDataExInc_holds valuationRingsChineseRemainder_holds

theorem GrdDataEx_holds : ExistsGaussReductionData := grdDataEx_of_fund GrdDataExFund_holds

end G
end PadicSections

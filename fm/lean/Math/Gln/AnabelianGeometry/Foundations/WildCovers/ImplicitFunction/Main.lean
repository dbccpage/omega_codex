import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.ImplicitFunction.Branches
import Gln.AnabelianGeometry.Foundations.WildCovers.ImplicitFunction.TateSeries

open Filter Topology

namespace PadicSections
namespace Y

open PadicSections.B

variable {q : ℕ} [Fact q.Prime]

theorem branch_implicit_function_on_disc : BranchImplicitFunctionOnDisc := branch_implicit_function_of_tateSeries powerSeries_isTateSeries_on_polydisc

end Y
end PadicSections

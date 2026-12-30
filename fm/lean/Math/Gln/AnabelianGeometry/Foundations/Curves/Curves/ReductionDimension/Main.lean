import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.DimensionFromFamily
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.SpanningFamily

noncomputable section

namespace PadicSections
namespace K

theorem finrank_reductionSpan_eq : RCore0_DimRed.{0} :=
  finrank_reductionSpan_eq_of_goodFamily fun _ _ _ _ _ _ _ _ _ G => exists_goodFamily_spanning G

end K
end PadicSections

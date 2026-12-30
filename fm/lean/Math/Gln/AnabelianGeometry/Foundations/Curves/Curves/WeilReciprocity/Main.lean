import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Determinant
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilReciprocity.Triangular

namespace PadicSections
namespace K

theorem weil_reciprocity_algClosed : PadicSections.V.WeilReciprocity₂.{0} := weil_reciprocity_of_determinant weil_determinant_step

end K
end PadicSections

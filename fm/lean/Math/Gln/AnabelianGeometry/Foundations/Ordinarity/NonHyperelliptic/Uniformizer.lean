import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Lemmas
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer

universe u

namespace PadicSections
namespace O

theorem uniformizersExist_holds : UniformizersExist.{u} := fun _ _ _ _ _ _ hF V =>
  PadicSections.Y.exists_isUnif_of_isFunField₆ hF V

end O
end PadicSections

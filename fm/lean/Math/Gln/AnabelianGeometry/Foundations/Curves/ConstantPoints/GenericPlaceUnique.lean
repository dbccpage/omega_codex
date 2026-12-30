import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPoints.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.GraphPlaceUnique

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem generic_place_unique : GenericPlaceUnique := by
  intro k L A F _ _ _ _ _ _ _ _ _ _ hB P Q hP hQ
  have hAA : IsAlgClosed (AlgebraicClosure F) := inferInstance
  have h := places_eq_of_congruent_ringHom (AA := AlgebraicClosure F) hB hAA (algebraMap L A) P.1 Q.1
    P.2.1 Q.2.1 hP hQ
  exact Subtype.ext (SetLike.ext h)

end G
end PadicSections

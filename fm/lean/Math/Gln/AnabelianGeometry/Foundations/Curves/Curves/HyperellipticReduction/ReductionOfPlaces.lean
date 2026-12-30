import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.PlaceReductionExists
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.PlaceReductionUnique
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.IndependenceOverPolynomials
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticReduction.DiscReduction

namespace PadicSections
namespace K

example : PlaceReductionExists.{0} := placeReductionExists_holds
example : PlaceReductionUnique₂.{0} := placeReductionUnique₂_holds
example : OneAndYLinearIndependent.{0} := oneAndYLinearIndependent_holds
example : PadicSections.J.DiscPlacesCommonReduction.{0} := discPlacesCommonReduction_holds

end K
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldHomomorphisms.GlobalFromKummer
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerMatching.MatchingPolynomials

namespace PadicSections
namespace G

theorem global_block_holds : BlockG := blockG_of_kummerClasses kummer_classes_of_linear_factors

end G
end PadicSections

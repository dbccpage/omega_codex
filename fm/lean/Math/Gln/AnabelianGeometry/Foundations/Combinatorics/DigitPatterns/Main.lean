import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Reduction
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Positions
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Rotation
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitFourier.Main
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitBoxes.Main
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitUnionBound.Main

namespace PadicSections
namespace G
namespace DigitBackgroundSet

theorem d6b_holds {K : Type} [Field K] : D6b (K := K) :=
  d6b_of_cut pos_holds digit_rotation_holds four_holds box_holds digit_union_bound_holds

end DigitBackgroundSet
end G
end PadicSections

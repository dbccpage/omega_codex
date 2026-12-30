import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.ReductionToMoving
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.Moving

namespace PadicSections
namespace G

theorem no_good_pair_criterion_holds : NoGoodPairCriterion := no_good_pair_criterion_of_moving good_pair_moving_holds

theorem bihomogeneous_criterion_holds : BihomogeneousCriterion := bihomogeneous_criterion_of_moving good_pair_moving_holds

end G
end PadicSections

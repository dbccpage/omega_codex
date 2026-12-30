import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConeSystem
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.GradingBinaryCuts
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.LowConeLaws
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConesAtPrimes
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ConesAtPlaces
import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.GradedConesAtPlaces

namespace PeriodBoundConeSystems
theorem groundStatement_holds : GroundStatement :=
  ground_of (kGoal @sysGoal @blkGoal @cutGoal) (cones_at_primes @sysGoal @cutGoal) @cones_at_places (graded_cones_at_places @blkGoal @cutGoal) smallField_rat
end PeriodBoundConeSystems

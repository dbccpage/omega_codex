import Gln.Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.AlmostFinite
import Gln.Functoriality.SmallRank.PadicHodgeTheory.ToricTower.PullbackCalculus

namespace PerfectRingCohomology
theorem almostFiniteness_holds (p : ℕ) [Fact p.Prime] : T.CohomologyAlmostFiniteness p := LP.pc1' AlmostQuasiCoherent.almostFin
end PerfectRingCohomology

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrbitSums.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrbitSums.GaloisInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrbitSums.IntegralExpansion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrbitSums.CharacterOrbitSum

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums
open AbsoluteGrothendieck.SecondMomentDistributions

theorem scalarOrbitSumBound_holds (p : ℕ) [Fact p.Prime] : ScalarOrbitSumBound p :=
  scalarOrbitSumBound_of_expansion_of_orbit_bound
    (fun _ he N _ s z n h0 w hw => sum_character_unit_mul_eq_zero he N s z n h0 w hw)
    (fun _ he N _ s z n => exists_bounded_character_expansion he N s z n)
    (fun _ he k N hk hkN w hw j => norm_sum_character_orbit_le he k N hk hkN w hw j)

end AbsoluteGrothendieck.ScaledProcyclicMoments.CharacterOrbitSums

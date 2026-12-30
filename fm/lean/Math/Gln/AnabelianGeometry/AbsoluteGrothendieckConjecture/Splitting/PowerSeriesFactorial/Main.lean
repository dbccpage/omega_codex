import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.CommonZeros

namespace AbsoluteGrothendieck.WeightTowerSplitting.Fact

variable (p : ℕ) [Fact p.Prime]

theorem iwasawa_power_series_factorial : Fact_Cut p := fun h => uniqueFactorizationMonoid_padicPowerSeries h

theorem coprime_family_common_zeros_count : Cnt_Cut p := common_zeros_count_of_no_common_prime

end AbsoluteGrothendieck.WeightTowerSplitting.Fact

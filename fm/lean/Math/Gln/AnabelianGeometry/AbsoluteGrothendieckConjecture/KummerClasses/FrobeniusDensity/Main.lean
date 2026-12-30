import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FrobeniusDensity.SplittingData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FrobeniusDensity.AnalyticDensity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.FrobeniusDensity.Norm
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃
open NumberField IsDedekindDomain

theorem fr_main_of (h1 : DegreeOnePrimesOffThinEstimate) (h0 : ThinSetClosureProperties) (hZ : Z_Cut) (hR : UnramifiedOffFiniteNorms)
    (hC : SplitPrimeCount) (hG : CyclicSubgroupOfIndex) : FrobeniusStatement := by
  intro L L' _ _ _ _ _ _ hc S hS
  exact frobeniusDensityAnalytic_of_prime_sum_estimates h1 h0 hZ L L' (fr_alg hR fr_norm fr_down hC hG hc) S hS

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.FrobeniusDensity₃

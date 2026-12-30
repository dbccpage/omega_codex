import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.FiniteSubgroups.OrderPClasses
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.ProPSurfaceExtensions.FiniteSubgroups.MaximalFiniteSubgroups

noncomputable section
namespace ProPGrothendieck.SO.D
theorem maximalFiniteSubgroups_of (ci : InfiniteIndexClosedSubgroups) (sd : SubgroupCohomologyStatement) (fx : FX) : MaximalFiniteSubgroups := by
  intro p hp B _ _ _ _ pr Y j cj ij oj nj ce α cα nα
  exact exists_maximal_finite_subgroups pr oj (eq_one_of_pow_prime_eq_one_of_mem_range ij) (fx p B pr Y j cj ij oj nj ce) (finite_orderP_classes ci sd pr cj ij oj α cα nα)
end ProPGrothendieck.SO.D

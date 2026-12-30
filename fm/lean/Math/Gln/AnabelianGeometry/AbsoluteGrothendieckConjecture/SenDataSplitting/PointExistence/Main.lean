import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.ModuleExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.MapOfLattices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.AdaptedData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.AlgebraicPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.Splitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.DeterminantOperator
namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem ex_main (he : isCompatibleRootsOfUnity p (eps p)) (hG : ∀ g : ℕ, Nonempty (GaussField₂ p g)) : GenusZeroDataExist p :=
  ex_of p (hodgeTate_jets_at_torsion_points p) (@cleanPairModule_holds p _) (@fullness_holds p _) (@rank_bound_holds p _) (@weight_one_dimension_holds p _)
    (@adapted_data_of_senCommutes p _ (senCommutesTwistedEquivariantMap_holds p)) (@map_of_lattices_holds p _) (@algebraic_points_holds p _) he hG

end AbsoluteGrothendieck.W71.Ex

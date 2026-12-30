import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.Splitting
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Assembly.DeterminantOperator
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.Fullness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.RankBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.MapOfLattices
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.WeightOneDimension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.AdaptedData
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.AlgebraicPoints


namespace AbsoluteGrothendieck.W71.Ex
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
variable (p : ℕ) [Fact p.Prime]

theorem ex_main_atEveryPrime (he : isCompatibleRootsOfUnity p (eps p)) (hG : ∀ g : ℕ, Nonempty (GaussField₂ p g)) : GenusZeroDataExistAtEveryPrime p :=
  ex_of_atEveryPrime p (hodgeTate_jets_at_torsion_points_atEveryPrime p) (@cleanPairModule_holds_atEveryPrime p _) (@fullness_holds_atEveryPrime p _) (@rank_bound_holds_atEveryPrime p _) (@weight_one_dimension_holds_atEveryPrime p _)
    (@adapted_data_of_senCommutes_atEveryPrime p _ (senCommutesTwistedEquivariantMap_holds_atEveryPrime p)) (@map_of_lattices_holds_atEveryPrime p _) (@algebraic_points_holds_atEveryPrime p _) he hG

end AbsoluteGrothendieck.W71.Ex

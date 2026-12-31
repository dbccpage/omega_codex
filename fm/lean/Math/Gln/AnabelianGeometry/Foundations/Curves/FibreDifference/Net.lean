import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.Net
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.ClosedSetData
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.GeometricStatements
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.RelationKey
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FiniteValuesStatement
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.LevelSets
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.FromKernel02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.NetClosedness
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.Bihomogeneous
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.ClosedSetData
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.NetClosedness
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.Main
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.Main

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem netPairLocusNoPrimeComponent_of_bihomogeneousCriterion : PadicSections.G.BihomogeneousCriterion → PadicSections.G.NetPairLocusNoPrimeComponent := by
  intro hX p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI c hc hnc H hH hirr hnd
  have : IsAlgClosed k := hI.2.2.2.2.2.2.1.1
  refine lemmaN N (fun s s' => ClassHasNoGoodReducedPair p l n (c + E3t n mp y g s - E3t n mp y g s'))
    (fun s _ h => hnc (by simpa using h)) (fun x => ?_) (fun x => ?_) (fun x => ?_) H hH hirr hnd
  · exact netPairLocus_closed_on_product hX hI c hc _ _ (N.RedX x) (N.RedX x)
      (exists_reduced_effective_divisor_sub_single hI x) (exists_reduced_effective_divisor_sub_single hI x)
  · exact netPairLocus_closed_on_product hX hI c hc _ _ (N.RedX x) N.Red
      (exists_reduced_effective_divisor_sub_single hI x) (exists_reduced_effective_divisor_netMember hI)
  · exact netPairLocus_closed_on_product hX hI c hc _ _ N.Red (N.RedX x)
      (exists_reduced_effective_divisor_netMember hI) (exists_reduced_effective_divisor_sub_single hI x)

theorem netPairLocusNoPrimeComponent_holds : PadicSections.G.NetPairLocusNoPrimeComponent := netPairLocusNoPrimeComponent_of_bihomogeneousCriterion bihomogeneous_criterion_holds

end G
end PadicSections

end

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.RelationData
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisor.NetClosedness
import Gln.AnabelianGeometry.Foundations.Curves.PlaneNets.Main
import Gln.AnabelianGeometry.Foundations.Curves.GoodTriples.Main

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem netNoBihomPrime_of_polynomial : PadicSections.G.BihomogeneousCriterion → PadicSections.G.NetNoBihomPrime := by
  intro hX p l n k F k' F' _ _ _ _ _ _ be mp y Z B₀ g W N φ hI c hc hnc H hH hirr hnd
  have : IsAlgClosed k := hI.2.2.2.2.2.2.1.1
  refine lemmaN N (fun s s' => ClassHasNoGoodReducedPair p l n (c + E3t n mp y g s - E3t n mp y g s'))
    (fun s _ h => hnc (by simpa using h)) (fun x => ?_) (fun x => ?_) (fun x => ?_) H hH hirr hnd
  · exact net_difference_closedness hX hI c hc _ _ (N.RedX x) (N.RedX x)
      (exists_reduced_effective_divisor_jLin_sub_point hI x) (exists_reduced_effective_divisor_jLin_sub_point hI x)
  · exact net_difference_closedness hX hI c hc _ _ (N.RedX x) N.Red
      (exists_reduced_effective_divisor_jLin_sub_point hI x) (exists_reduced_effective_divisor_jLin hI)
  · exact net_difference_closedness hX hI c hc _ _ N.Red (N.RedX x)
      (exists_reduced_effective_divisor_jLin hI) (exists_reduced_effective_divisor_jLin_sub_point hI x)

theorem netNoBihomPrime_holds : PadicSections.G.NetNoBihomPrime := netNoBihomPrime_of_polynomial bihomogeneous_criterion_holds

end G
end PadicSections

end

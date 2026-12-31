import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroTree.Assembly
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CrossingHomomorphism.QuotientGraphFlows

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OrthogonalTreeFlows
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem quotientFlowsEqHomValues_holds : quotientFlowsEqHomValues p := by
  intro F _ _ _ _ _ _ g a b k c H V _ _ _ _ _ o t hT hU Ω _ _ r hc hd o' t' ho' ht'
  exact AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism.flow_iff_exists_hom_eq_unit_mul p H hT hU Ω r hc hd o' t' ho' ht'

theorem crossingZeroOfVertexHomDifference_holds : crossingZeroOfVertexHomDifference p := by
  intro F _ _ _ _ _ _ g a b k c H V _ _ _ _ _ o t hT Ω r hc hd ωs xs hxs s hPh f hf z v
  exact AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism.crossing_invariant_of_single_mem_range p H hT Ω r hc hd ωs xs hxs s hPh f hf z v

theorem genusZeroTreeStatement_holds : GenusZeroTreeStatement p := genusZeroTreeStatement_of_flows_of_crossing p (quotientFlowsEqHomValues_holds p) (crossingZeroOfVertexHomDifference_holds p)
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OrthogonalTreeFlows

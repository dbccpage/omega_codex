import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusDegreeThree.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.MagnusDegreeThree.MagnusAction


namespace AbsoluteGrothendieck.MagnusFoxCusps.ReducedMagnusExpansion
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.SenOperatorDepthTwo
  AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable (p) in
theorem g6n_main_atEveryPrime : G6N_Cut_atEveryPrime p := by
  intro hN H0 V _ _ _ _ _ _ ρ g m α β x e hH μ A Θ hμ hA hΘ hG4
  have hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p)) := hH.2.1
  have hp2 : 2 ≤ p := hH.1
  have hμb := isMagnusSeries_magnusCoordHandleWords hμ
  have hB2 := ab_act_atEveryPrime hH hμ 2
  have hB3 := ab_act_atEveryPrime hH hμ 3
  obtain ⟨Θb, hΘb⟩ := continuousRep_has_derivative_atEveryPrime p _ H0 (SurfaceCoordinateActionMatrix p H0 ρ α β μ 2) hp2 hH0 hB2.2.2
  obtain ⟨Θ3, hΘ3⟩ := continuousRep_has_derivative_atEveryPrime p _ H0 (SurfaceCoordinateActionMatrix p H0 ρ α β μ 3) hp2 hH0 hB3.2.2
  have hblk := blk_of hN hH0 hμ hA hB2 hΘ hΘb
  obtain ⟨ω, c, hω, hE⟩ := exists_degree_three_equations hH0 hμb hB2 hB3 hΘb hΘ3 (x (Fin.last m))⁻¹ (einv p e)
    (einv_cont_atEveryPrime hH) (einv_ofAdd_one_eq_last_inv_atEveryPrime hH) (map_last_inv_eq_einv_chi_atEveryPrime hH) (magnusCoordHandleWords_inv_last_cusp_atEveryPrime hH hμ)
  exact transfer hblk hG4 fun y y' u hy hy' hu =>
    kernelBlockZeroOfEquations_holds p (g * 2) Θb (g4b hblk hG4) ω c hω hE y y' u hy hy' hu

end

end AbsoluteGrothendieck.MagnusFoxCusps.ReducedMagnusExpansion

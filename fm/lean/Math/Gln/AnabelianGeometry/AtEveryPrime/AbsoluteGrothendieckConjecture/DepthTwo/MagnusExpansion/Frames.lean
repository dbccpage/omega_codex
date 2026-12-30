import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Frames
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.SenConverseStatement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem existsFramesAtEveryLevel_holds_atEveryPrime : existsFramesAtEveryLevelAtEveryPrime p := by
  intro I _ _ _ Hr U hp2 hHo hU
  have hp3 : 2 ≤ p := by
    have := (Fact.out : p.Prime).two_le
    omega
  have hUb := isIntegralContinuousCocycle_map p (padicIntReduction p (AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p))
    (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.norm_padicIntReduction_le_one _) (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.smul_padicIntReduction _)
    (red_cont p _) Hr U hU
  have hUn := isIntegralContinuousCocycle_map p (rankOneBaseCp p).ι AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.norm_rankOneBaseCp_coe_le_one
    (fun σ x => AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ x) (exists_norm_rankOneBaseCp_le_of_pow_dvd p) Hr U hU
  obtain ⟨H', c, h1, h2, h3⟩ := AbsoluteGrothendieck.MultivariableSenOperator.TA.exists_isOpen_subgroup_hasFrameAtLevel_atEveryPrime hp3 (AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltDataAtEveryPrime p hp2) I Hr
    (fun σ i j => padicIntReduction p (AbsoluteGrothendieck.SenDataFromTilt.T1.TiltField p) (U σ i j)) (fun _ => repMatrixComplexPadic p U) hHo hUb
    (fun _ => hUn) (fun n σ _ i j => norm_sub_sharp_padicIntReduction_le p (AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltDataAtEveryPrime p hp2) n (U σ i j))
  exact ⟨H', c, h1, h2, h3⟩

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top

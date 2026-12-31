import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.BidegreeFiltration
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions


namespace AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem bidegreeSpaceBasicProperties_of_frameExists_atEveryPrime (hFr : FrameExistsAtEveryPrime p) : BidegreeSpaceBasicPropertiesAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ hC V hVn hVo
  obtain ⟨H, R, x, w, hF⟩ := hFr H0 F ρ hC V hVn hVo
  refine ⟨fun D hD => poly_fin p ρ V hF D hD, fun D h hh => continuous_of_mem_bidegreeProductSpan p ρ V D hh,
    fun D D' => poly_inf p ρ V hF D D', fun D hD h hh u => translate_mem_bidegreeProductSpan p ρ V D hD hh u,
    fun d h hh u => ?_, fun N hN d h hh => poly_mon_restr p ρ hN d hh,
    fun j h hh l hl => dif_eq_zero_of_mem_bidegreeProductSpan p ρ V j h hh l hl, fun j h hh q => extendByZero_mem_Pol p ρ V hVo j hh q,
    fun j => SS_totalDegreeBelow_subset_Pol p ρ V j, fun D => ⟨bidegreeDifferenceSubmodule p ρ V D, rfl⟩⟩
  obtain ⟨l0, l1, h0, h1, hl0, hl1, rfl⟩ := hh
  have := poly_mon_diff p ρ V l0 l1 hl0 hl1 u
  rwa [show (l0.length, l1.length) = d from Prod.ext h0 h1] at this

end

end AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences

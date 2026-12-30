import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferenceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.BidegreeFiltration
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Polynomial.FiniteDimensional
namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
open AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem bidegreeSpanBasicFacts_of_frameExists (hFr : FrameExists p) : BidegreeSpanBasicFacts p := by
  intro H0 F _ _ _ _ _ _ _ ρ hC V hVn hVo
  obtain ⟨H, R, x, w, hF⟩ := hFr H0 F ρ hC V hVn hVo
  refine ⟨fun D hD => poly_fin p ρ V hF D hD, fun D h hh => continuous_of_mem_bidegreeSpan p ρ V D hh,
    fun D D' => poly_inf p ρ V hF D D', fun D hD h hh u => translate_mem_bidegreeSpan_of_isLowerSet p ρ V D hD hh u,
    fun d h hh u => ?_, fun N hN d h hh => poly_mon_restr p ρ hN d hh,
    fun j h hh l hl => iterated_difference_bidegreeSpan_eq_zero p ρ V j h hh l hl, fun j h hh q => extension_mem_pol_of_bidegreeSpan p ρ V hVo j hh q,
    fun j => polyDifference_subset_pol_succ p ρ V j, fun D => ⟨polyDifferenceSubmodule p ρ V D, rfl⟩⟩
  obtain ⟨l0, l1, h0, h1, hl0, hl1, rfl⟩ := hh
  have := poly_mon_diff p ρ V l0 l1 hl0 hl1 u
  rwa [show (l0.length, l1.length) = d from Prod.ext h0 h1] at this

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.U

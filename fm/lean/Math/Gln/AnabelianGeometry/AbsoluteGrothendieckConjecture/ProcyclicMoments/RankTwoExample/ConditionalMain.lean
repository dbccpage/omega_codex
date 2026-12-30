import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RankTwoExample.OrderTwoGrowth
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RankTwoExample.OrderOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RankTwoExample.Equivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RankTwoExample.Integrality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RankTwoExample.Linearity

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem haarRankTwoExample_of_abelian (hAb : ∀ V : Subgroup (MultiplicativePadicPlane p), IsOpen (V : Set (MultiplicativePadicPlane p)) → HasAbelianisationCoordinates p V) :
    HaarRankTwoExample p :=
  ⟨plφ, 1, plQ, 2, continuous_plane_automorphism, plane_proP, one_U2, fun V hV =>
    ⟨hAb V hV, plane_hasLinearRankGrowth V hV, plane_hasCosetGrowthOrder_two V hV, plane_hasIntegralCharacterTransform V hV, hypE_rankTwoExample V, hypO1_rankTwoExample V hV⟩,
    invariant_conj_padicPlane, plf, fun d hd => f_vanish d (rankTwoExample_coord_zero_eq_zero_of_mem_ZZ1 d hd), plane_distribution_apply_ne⟩

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample

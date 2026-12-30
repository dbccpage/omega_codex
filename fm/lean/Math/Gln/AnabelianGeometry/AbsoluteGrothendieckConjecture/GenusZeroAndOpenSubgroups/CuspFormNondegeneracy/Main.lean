import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspFormNondegeneracy.Nondegenerate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CuspFormNondegeneracy.Injectivity

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
variable (p : ℕ) [Fact p.Prime]

theorem comapHomsGivenByValues_holds : comapHomsGivenByValues p := by
  intro F _ _ _ _ _ _ g n α β x _ _ D _ _ _ _ _ _ G A B i i' r t c0 hD _ hr V hV m cu τ μ y hC L hL
    h1 h2 h3
  exact comap_hom_eq_zero_of_vanishes_on_generators p hD hr V hV hC L hL h1 h2 h3

theorem cuspidalFormNondegenerate_holds : CuspidalFormNondegenerate p := cuspidalFormNondegenerate_of_comapHoms p fun _ => comapHomsGivenByValues_holds p
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.BetaCaseModular

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.InertiaKummerStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CoverHomologyAutomorphisms.PadicIntegersFreeProP

namespace AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups
open AbsoluteGrothendieck.SecondMomentDistributions
variable (p : ℕ) [Fact p.Prime]

theorem proPPadicPowers_holds : AbsoluteGrothendieck.PuncturedLineInertia.ProPPadicPowers p := by
  intro F _ _ _ _ _ _ y hP
  exact AbsoluteGrothendieck.CrossedHomProP.Inst.exists_padicInt_continuous_hom_apply_one p hP y

end AbsoluteGrothendieck.PuncturedLineInertia.ProPGroups

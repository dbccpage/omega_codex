import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.SeriesVanishing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ForgetfulDescent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.UniversalCocycles

namespace ProPGrothendieck.FourPuncturedLine
theorem scalarsOnManyMembers_holds : ScalarsOnManyMembers := by
  intro p _ B _ _ _ χ Y _ n H
  obtain ⟨κ, c, k3, k1, k0, ex⟩ := exists_universal_character_and_cocycles Y.A.N.S
  exact mem_kernel_of_scalar_action Y eval_series_ne_zero_of_ne_zero c k3 k1 k0 ex n H
theorem scalarsOnManyMembers_of_base_statement (_p0 : ProPGrothendieck.FourPuncturedLine.P0) : ProPGrothendieck.FourPuncturedLine.ScalarsOnManyMembers := scalarsOnManyMembers_holds
end ProPGrothendieck.FourPuncturedLine

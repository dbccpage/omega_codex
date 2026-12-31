import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CuspExponent.ThreeCuspInequality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.DensityOnePoint.UnitTripleSum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Main

namespace AbsoluteGrothendieck.LocalLinesDensityOne.Un
open AbsoluteGrothendieck.LocalLinesDensityOne
noncomputable section

theorem uniform_exponent_of_kum_genF_genI (hK : Kum_Cut) (hG : InertiaMovesRootsAtPoint) (hGI : InertiaMovesRootsAtInfinity) : Unif_Cut := by
  intro k _ _ E _ _ _ _ _ _ pr ε m x K _ _ y Ω _ _ _ _ _ ι N _ π M hε hm hy hL hk hn
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨O, f, x', ν, r, h, hD, hu, hh⟩ := exists_uniform_unit_cusp_exponent (Ω := Ω) hK hG hGI hε hm hy hL hk
  exact ⟨h, hu, line_of_uniform_exponent hL hk hn hD hh⟩

theorem t2_of_kum_genF_genI (hK : Kum_Cut) (hG : InertiaMovesRootsAtPoint) (hGI : InertiaMovesRootsAtInfinity) : T2_Cut := by
  intro k _ _ E _ _ _ _ _ _ pr ε m x K _ _ y Ω _ _ _ _ _ ι N _ π M hm1 hε hm hy hL hk hn hF
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨O, f, x', ν, r, h, hD, hu, hh⟩ := exists_uniform_unit_cusp_exponent (Ω := Ω) hK hG hGI hε hm hy hL hk
  have h1 : h = 1 := AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint.unit_eq_one_of_lt_triple_val_sum M h hu fun a b c hs => three_cusp_inequality hK hm1 hε hm hy hL hk hF hD hh a b c hs
  subst h1
  exact line_of_uniform_exponent hL hk hn hD hh

theorem genF_holds : InertiaMovesRootsAtPoint := LineInertia.ge_gen

theorem genI_holds : InertiaMovesRootsAtInfinity := LineInertia.inertia_moves_roots_X_inv_at_infinity

theorem uniform_cusp_exponent_of_kummer (hK : Kum_Cut) : Unif_Cut := uniform_exponent_of_kum_genF_genI hK genF_holds genI_holds

theorem t2_of_kum (hK : Kum_Cut) : T2_Cut := t2_of_kum_genF_genI hK genF_holds genI_holds

end
end AbsoluteGrothendieck.LocalLinesDensityOne.Un

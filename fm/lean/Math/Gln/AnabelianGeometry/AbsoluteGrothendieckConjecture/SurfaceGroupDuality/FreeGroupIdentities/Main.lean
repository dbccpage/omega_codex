import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.FreeGroupIdentities.CupSkewSymmetry
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.FreeGroupIdentities.RelatorBlocks

namespace AbsoluteGrothendieck.ProPSurfaceGroupDuality.FreeGroupIdentities
open AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.ProPSurfaceGroupDuality.DualityTheorem Matrix

theorem surface_free_group_identities : Alg_Cut := by
  intro R _ g n u hu
  refine ⟨fox_eq_dotProduct_rho u, boundary_dotProduct_relatorVector_eq_zero u hu, isUnit_relatorVector_cusp u, cup_mat u, cup_cb_eq_fox u, cup_bd u hu,
    freeGroupIdentity_cup_skew u, cup_zero u, ?_⟩
  intro h1 a w
  subst h1
  exact cup_trivial_character_eq_sum a w

end AbsoluteGrothendieck.ProPSurfaceGroupDuality.FreeGroupIdentities

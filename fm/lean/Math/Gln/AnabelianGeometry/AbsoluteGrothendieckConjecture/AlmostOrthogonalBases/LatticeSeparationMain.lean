import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.LatticeSeparation

namespace AbsoluteGrothendieck.UniformSenBounds.Core

theorem positive_distance_from_lattice_image : positiveDistanceFromLatticeImage := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S z hz
  exact exists_pos_le_norm_sub_lattice_image S z hz

end AbsoluteGrothendieck.UniformSenBounds.Core

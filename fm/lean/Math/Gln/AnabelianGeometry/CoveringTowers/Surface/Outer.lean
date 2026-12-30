import Gln.AnabelianGeometry.CoveringTowers.Surface.Automorphisms
import Gln.AnabelianGeometry.CoveringTowers.Surface.InfiniteIndex

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower

theorem outerActionTheorem : OuterActionTheorem := fun p g _ _ hg =>
  ⟨extensionsAreOuterActions (SurfaceGroup.center_eq_bot hg), fun k hk =>
    have := Profinite.totallyDisconnectedSpace_quotient _ (isClosed_derived_top (E := SurfaceGroup p g) k)
    extensionsAreOuterActions (SurfaceGroup.center_quotient_eq_bot hg hk)⟩

end MainClauses.AnabelianReciprocity.Tower

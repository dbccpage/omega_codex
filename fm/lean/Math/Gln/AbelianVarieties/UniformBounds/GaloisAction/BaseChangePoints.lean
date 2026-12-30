import Gln.AbelianVarieties.UniformBounds.TorsionCoordinates
import Gln.AbelianVarieties.UniformBounds.Homomorphisms.GroupObjects

set_option autoImplicit false

theorem AbelianUniformBounds.P.up : AbelianUniformBounds.GeometricPointsBaseChange := fun _ _ A _ => AbelianUniformBounds.P.HomOverAlgebraicClosure.up _ (by simp [AbelianTheorem.specMap]) A.toGrp

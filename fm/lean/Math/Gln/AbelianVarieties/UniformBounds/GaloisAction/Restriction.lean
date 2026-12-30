import Gln.AbelianVarieties.UniformBounds.TorsionCoordinates
import Gln.AbelianVarieties.UniformBounds.GaloisAction.AlgebraicNumbers

set_option autoImplicit false

theorem AbelianUniformBounds.P.res : AbelianUniformBounds.GaloisRestrictionExistence := fun _ e _ hK => ⟨AbelianUniformBounds.P.Res.r e hK, AbelianUniformBounds.P.Res.r_spec e hK⟩

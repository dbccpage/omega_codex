import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.SeparabilityBezoutIdentity
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs

theorem generically_separable_iff_separable : HilbertianFields.GenericallySeparableIffSeparable := fun _ _ _ _ ι h inj => ⟨fun ⟨_, _, _, d0, e⟩ => SeparabilityBezoutIdentityLemmas.separable_map_of_bezout₂ ι h inj d0 e, SeparabilityBezoutIdentityLemmas.exists_bezout_of_separable_map ι h inj⟩

end HilbertianFields.HilbertianProofs

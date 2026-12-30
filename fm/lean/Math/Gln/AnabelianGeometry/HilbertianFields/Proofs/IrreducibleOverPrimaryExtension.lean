import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.SeparableFactorsDescend
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs

theorem irreducible_over_primary_extension : HilbertianFields.IrreducibleOverPrimaryExtension := fun _ _ _ _ _ f h hi hs => PrimaryExtension.irreducible_map_of_separably_closed_in f h hi hs

end HilbertianFields.HilbertianProofs

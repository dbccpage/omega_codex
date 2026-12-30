import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.CommonEigenspaces
set_option autoImplicit false
namespace HilbertianFields.HilbertianProofs
theorem bounded_index_reducible_of_abelian_normal : HilbertianFields.BoundedIndexReducibleOfAbelianNormal := fun _ _ _ _ _ _ _ _ _ _ ρ C _ hc hs => CommonEigenspaces.exists_normal_index_le_factorial_stable_subspace ρ C hc hs
end HilbertianFields.HilbertianProofs

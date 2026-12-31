import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
import Gln.AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
set_option autoImplicit false
namespace HilbertianFields
def HilbertianIffRootlessHilbertian : Prop := ∀ (K : Type) [Field K], Hilbertian K ↔ RootlessHilbertian K
end HilbertianFields

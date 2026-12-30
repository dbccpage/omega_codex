import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.UnitaryCentralCharacter
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.JointIntegrability
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
def LocClose : Prop := ∀ (F k : Type) [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k], LocalCorrespondence.LocalDataNonempty →
  ∀ (G : Glob F k) (m r' : ℕ), Odd (m + 1) → 2 * (r' + 1) < m + 1 → InertLocalIdentityUnitary G m r' ∧ SplitLocalIdentityUnitary G m r'
end ArtinGalois.EllipticWhittakerLocal

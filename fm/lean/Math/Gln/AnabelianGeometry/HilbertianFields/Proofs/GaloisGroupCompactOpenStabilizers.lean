import Gln.AnabelianGeometry.HilbertianFields.GroupStatements
import Gln.AnabelianGeometry.HilbertianFields.Proofs.GaloisOrbitsAndCompactness
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs

theorem galois_group_compact_open_stabilizers : HilbertianFields.GaloisGroupCompactOpenStabilizers := fun _ _ _ _ _ _ => ⟨GaloisOrbitsAndCompactnessLemmas.compactSpace_galoisGroup, fun x => ⟨stabilizer_isOpen_of_isIntegral x, GaloisOrbitsAndCompactnessLemmas.finite_galois_orbit x⟩⟩

end HilbertianFields.HilbertianProofs

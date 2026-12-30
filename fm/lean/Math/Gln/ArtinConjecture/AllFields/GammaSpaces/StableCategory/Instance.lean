import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.StableData
import Gln.ArtinConjecture.AllFields.GammaSpaces.SphericalLifts.Picard
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.StableOperations
namespace ArtinAllFields.GammaSpaceModel
open ArtinAllFields.SphereSpectrum
variable {p : ℕ} [Fact p.Prime]

theorem stable (hp : p ≠ 2) : Stable p where
  cat I J K _ _ _ := catLaws I J _ _ K
  kan I J _ _ := kanLaws p I J
  tens I J _ _ := tensLaws p I J
  witt I J _ _ := wittLaws p I J
  pic G _ := by
    constructor <;> rintro U o β ⟨a⟩ -
    · obtain ⟨b, h⟩ := smashProductLift_exists_inv o β a
      exact ⟨b.cls, h⟩
    · exact smashProductLift_sqrt o hp β a

instance stableOps [h : Stable p] : SphereSpectrum.Pat.StableOps p := SphereSpectrum.Pat.Ops.stableOps_dataOf h

end ArtinAllFields.GammaSpaceModel

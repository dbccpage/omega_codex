import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.PlacesAndCharacters.Part01
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevOnLine.Main
import Gln.AnabelianGeometry.Foundations.Assembly.PlacesAndCharacters.Part02

namespace PadicSections
namespace G

theorem blockM_holds : BlockM :=
  blockM_of_cheb ChebotarevTwoPointsProof.chebotarevTwoPoints_holds

theorem placesAndCharacters_holds : BlockM ∧ BlockT :=
  ⟨blockM_holds, blockT_holds⟩

end G
end PadicSections

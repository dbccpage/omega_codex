import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.PlacesAndCharacters.Part01
import Gln.AnabelianGeometry.Foundations.Valuations.Approximation.Main
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerReadings.Main

namespace PadicSections
namespace G

theorem blockT_holds : BlockT :=
  blockT_of_open fixedFieldApproximation_holds (degreeCompCongrOverFields_of (proRWitnessOverFields_of_ap fixedFieldApproximation_holds))

end G
end PadicSections

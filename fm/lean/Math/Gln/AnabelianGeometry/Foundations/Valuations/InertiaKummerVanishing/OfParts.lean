import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.PlaceCorrespondence.Main
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.OfSylowGenerator
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.SylowConjugation

namespace PadicSections
namespace G

theorem inertiaKummerVanishingSylow_of (hS1 : ProLPartModOpenSubgroup) (hS3 : CharacterTrivialOfConstantValue) : InertiaKummerVanishingSylow :=
  inertiaKummerVanishing_of_sylow_parts hS1 inertialMemSylowClosure_holds hS3

end G
end PadicSections

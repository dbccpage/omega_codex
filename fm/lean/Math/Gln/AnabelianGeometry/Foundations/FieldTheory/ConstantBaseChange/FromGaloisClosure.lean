import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.ConstantBaseChange.ChoiceAssembly
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAbove.Finiteness
import Gln.AnabelianGeometry.Foundations.FieldTheory.MonogenicModel.Main

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem extensionChoice_of_galoisClosure (hG : ExistsGaloisClosureRationalPlaces) : BCPick :=
  baseChangeChoice_of_above_model_galois finiteValuationsAbove_proof modelConstantExtension_proof hG

end KummerReductionSourceData
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.ExtensionChoice
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.GoodExtension
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.ResidueAlgebraic
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.FiniteZerosPoles
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.SeparatingRoot

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem baseChangeChoice_of_above_model_galois (hAb : FiniteValuationsAbove) (hMD : ModelConstantExtension) (hGal : ExistsGaloisClosureRationalPlaces) :
    BCPick :=
  extensionChoice_of_rationalPlaceEnlargement (existsRationalPlaceEnlargement_of_parts powOfSeparatingElement_holds residueAlgebraicOverConstants_holds (finiteZerosAndPoles_of_finite_above hAb) hAb
    hMD hGal)

end KummerReductionSourceData
end G
end PadicSections

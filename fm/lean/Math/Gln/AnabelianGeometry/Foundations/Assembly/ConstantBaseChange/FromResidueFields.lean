import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.ConstantBaseChange.FromChoice
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantBaseChange.FromGaloisClosure
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.Main
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompositumFunctionField.Main

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem of_qr (hR : CompositumRationalPlaces) : GaloisSideBaseChange :=
  etaleBaseChangeTopIso_of (extensionChoice_of_galoisClosure (existsGaloisClosureRationalPlaces_of compositumConstants_proof hR))

end KummerReductionSourceData
end G
end PadicSections

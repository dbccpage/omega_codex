import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.FourConditions
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.FiniteGalois
import Gln.AnabelianGeometry.Foundations.FieldTheory.CompositumMonogenic.Main

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem existsGaloisClosureRationalPlaces_of (hF : CompositumConstants) (hR : CompositumRationalPlaces) : ExistsGaloisClosureRationalPlaces :=
  existsGaloisClosure_of_compositum compositumFiniteGalois_holds hF compositumModel_proof hR

end KummerReductionSourceData
end G
end PadicSections

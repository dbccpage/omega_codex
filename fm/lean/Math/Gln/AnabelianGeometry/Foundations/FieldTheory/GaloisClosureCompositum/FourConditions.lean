import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.Transport
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisClosureCompositum.Defs

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem existsGaloisClosure_of_compositum (hG : CompositumFiniteGalois) (hF : CompositumConstants)
    (hM : CompositumModel) (hR : CompositumRationalPlaces) : ExistsGaloisClosureRationalPlaces :=
  existsGaloisClosureRationalPlaces_of_insideClosure galoisExtTransferToClosure_holds (galoisExtInsideClosure_of_compositum hG hF hM hR)

end KummerReductionSourceData
end G
end PadicSections

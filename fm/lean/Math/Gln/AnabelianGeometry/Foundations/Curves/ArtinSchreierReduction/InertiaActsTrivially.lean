import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.GoodReductionAtRationalPoints
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.Unramified
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierReduction.FibresExist

namespace PadicSections
namespace G

theorem picTorsionGoodReduction_of_valuationRings (hGood : ArtinSchreierGoodReduction) (hVal : RatFuncClosureValuationRings) : PicTorsionGoodReduction :=
  picTorsion_goodReduction_of_fibres hGood artinSchreier_fibres_exist hVal

theorem picTorsionUnramifiedOffInfinity_of_valuationRings (hGood : ArtinSchreierGoodReduction) (hVal : RatFuncClosureValuationRings) : PicTorsionUnramifiedOffInfinity :=
  picTorsion_unramified_off_infinity_of_goodReduction hGood artinSchreier_fibres_exist hVal

end G
end PadicSections

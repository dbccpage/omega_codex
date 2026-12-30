import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.TorsionCriterion
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.PicZeroReduction

namespace PadicSections
namespace G

theorem picTorsionCardConstantsChange_of (hD : PlaceDegreeConstantsChange) (hE : PicZeroEquivOfPlaceDegree) : PicTorsionCardConstantsChange :=
  fun K₁ K₂ F _ _ _ _ _ h n => card_pic0Tors_constantsChange hD hE K₁ K₂ F h n

theorem goodTripleIffTorsionCount_of_tr (hLev : LayerFieldHypotheses) (hTrG : GenusConstantsChange) (hD : PlaceDegreeConstantsChange)
    (hE : PicZeroEquivOfPlaceDegree) : GoodTripleIffTorsionCount :=
  goodTripleIffTorsionCount_of hLev hTrG (picTorsionCardConstantsChange_of hD hE)

end G
end PadicSections

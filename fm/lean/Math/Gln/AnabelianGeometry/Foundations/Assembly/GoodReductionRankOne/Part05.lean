import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReductionRankOne.Part04
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.Layer02

noncomputable section

namespace PadicSections
namespace G

theorem rankOneGoodReductionOfPicTorsion_of_unramified (hUnr : LayerResidueExtensionUnramified) (hPl : LayerResidueUnramifiedOffPlaces) : RankOneGoodReductionOfPicTorsion :=
  rankOneGoodReductionOfPicTorsion_of_residue hUnr (goodRingResidueExtension_of_unramified (grdOne2R4_of_unr hUnr) hUnr) hPl

end G
end PadicSections

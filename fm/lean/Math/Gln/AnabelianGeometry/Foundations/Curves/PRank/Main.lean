import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PRank.ConditionalMain
import Gln.AnabelianGeometry.Foundations.Curves.CartierInjectivity.Main
import Gln.AnabelianGeometry.Foundations.Curves.RegularForms.PullbackRegular
import Gln.AnabelianGeometry.Foundations.Curves.PRank.OpenStabiliser
import Gln.AnabelianGeometry.Foundations.Curves.PRank.RootsInTower

namespace PadicSections
namespace G

theorem bOut_main : PartnerCoversCharTwo :=
  bOut_of bPicFix bFixDim (BSplitG_main regular_iff_pullback_regular BSplitE5_main BSplitI_main) bOrd_main

theorem variantCharTwoThirdStep_of_picTorsionTransfer (hT : OpenLevelAbstractSetting) (hD : MaxProLIsDivisible) (hB : PicTorsionTransferRootsOfUnity) : VariantCharTwoThirdStep :=
  bBlock_left hT (bRootOf_div hD) stabilizerOpen_holds hB

end G
end PadicSections

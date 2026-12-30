import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.KummerRelationDivisors
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.CoverInvariants
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.TripleMatching
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.PicZeroTorsionCount
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.RootStabilizer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.KummerStep
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.KummerCorrespondencePrimePower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.UnramifiedKummerStep
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.KummerCorrespondencePrimeLevel
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.LayerFunctionField
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.LayerPlaces

noncomputable section

namespace PadicSections
namespace G

open B

theorem layersAreFunFieldsPrimeNeZero_of (hC : ExtensionSameCharacteristic) : LayersAreFunFieldsPrimeNeZero := by
  intro p l k L A _ _ _ _ _ hp hl hlp hs H hH
  obtain ⟨hac, hff⟩ := layersAreFunFields_holds p l k L A hp hl hlp hs H hH
  refine ⟨hac, hff, ?_⟩
  intro e
  have : CharP (fixedLayer H) p := charP_fixedLayer hC hs H
  have e2 : ((l : ℕ) : fixedLayer H) = 0 := by
    have := congrArg (fun x : fullTowerLayerConstants (fixedLayer H) => (x : fixedLayer H)) e
    simpa using this
  exact hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 ((CharP.cast_eq_zero_iff (fixedLayer H) p l).1 e2)).symm

theorem partnerLayerPlaceBijection_of : PartnerLayerPlaceBijection := by
  intro p l k L A k' L' A' _ _ _ _ _ _ _ _ _ _ al z z' be h hb hA H hH
  exact exists_layer_place_bijection al be h hA.1 H hH

theorem layerPrincipalMatchOddChar_of_leaves (hPic : PicHypConstantsChange) (hG : GenusConstantsChange) (hSd : GoodTripleIffTorsionCount) :
    LayerPrincipalMatchOddChar := by
  obtain ⟨hLev, hCst, hDv, hGn, hBK⟩ := layer_cover_facts_of_pic_and_genus_change hPic hG
  have hF := layersAreFunFieldsPrimeNeZero_of extensionSameCharacteristic_holds
  exact layerPrincipalMatchOddChar_of hF layerPlaceLiesUnder_holds partnerLayerPlaceBijection_of
    (coverDataOnEveryLayer_of hLev hCst hDv kummerStepLayer_holds layerKummerStepPartner_holds hBK hGn
      (poweredKummerRelationExists_of hLev layerPlaceLiesUnder_holds kummerStepUnramifiedOrder_holds hDv kummerStepLayer_holds primeKummerStepPartner_holds)
      (goodTriplesMatched_of hDv kummerStepLayer_holds layerKummerStepPartner_holds hSd (layerPicTorsionCard_of hF) rootsSameStabilizer_holds))

end G
end PadicSections

end

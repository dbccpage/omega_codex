import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShiftsAndExchanges
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.BlocksOfMeans
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ShortShifts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Existence
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.ValuesAtCentres
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.HighOrderShears
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.SumsAndProducts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Variance
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.KernelOfReduction
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.Presentation

open Filter
namespace TranscendenceDegreeOne.E
def HullPointLaws : Prop := AllH fun h => h.Nms ∧ h.CvG ∧ h.Hul ∧ h.HullReadingLaws ∧ h.Prd ∧ h.Sho ∧ h.OLaw ∧ h.Star ∧ h.AllB fun B => B.End ∧ B.Var
theorem hullPointLaws_holds : HullPointLaws := fun k A dg 𝒮 𝒮₁ => by
  filter_upwards [names_shifts_exchanges k A dg 𝒮 𝒮₁, hullPoint_exists k A dg 𝒮 𝒮₁, values_at_centres k A dg 𝒮 𝒮₁, hull_product k A dg 𝒮 𝒮₁, hull_short_shifts k A dg 𝒮 𝒮₁, high_order_shears_along_centre k A dg 𝒮 𝒮₁]
    with C M H X P S O 𝕂 ℛ 𝒞 _ _ _ _ c a b d e V _ h
  have M := M 𝕂 ℛ 𝒞 c a b d e V h
  obtain ⟨G, H⟩ := H 𝕂 ℛ 𝒞 c a b d e V h M
  have X := X 𝕂 ℛ 𝒞 c a b d e V h M H
  have P := P 𝕂 ℛ 𝒞 c a b d e V h M G H X
  have S := S 𝕂 ℛ 𝒞 c a b d e V h M G H
  have O := O 𝕂 ℛ 𝒞 c a b d e V h M G H X
  exact ⟨M, G, H, X, P, S, O, TS.star ⟨M, H, X⟩ MumfordTateTateForms.LU.polynomialPresentation_holds O, fun _ _ _ _ _ _ B => ⟨TE.fin B ⟨M, H, X⟩ P, TE.var B ⟨M, H, X⟩ P S⟩⟩

end TranscendenceDegreeOne.E

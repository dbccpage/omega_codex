import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.QuotientLeafSplitting
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.Main

namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting
open AbsoluteGrothendieck.L0
variable {p : ℕ} [Fact p.Prime]

theorem cosetSenDataViaQuotient_holds_atEveryPrime : cosetSenDataViaQuotientAtEveryPrime p := by
  intro hp3 F S d' e' act' c' up' O hW4 hsD htM L Y C0 hC0 dA eA actA cA upA hHT q hq hqe lam mu hW
    R H0 H1 U T0 n1 cc hGal hSen m ze hze
  obtain ⟨D, ⟨hR, -, -, hT⟩, hN⟩ := torsionCosetPullback_properties_atEveryPrime hp3 F S O hW4 hsD htM L Y C0 hC0 hHT q hq hqe lam mu hW
    R H0 H1 U T0 n1 cc hGal hSen m ze hze
  exact ⟨D, ⟨hR, hT⟩, hN⟩

theorem splittingOnTorsionTranslates_of_quotientLeaf_atEveryPrime (hQ : 2 ≤ p → hodgeTateQuotientExists p) (hLf : LeafExists p) (hB : LeafBaseOverGaussFieldAtEveryPrime p) (hT : SenBundleRestrictionSplitsEmb p)
    (hS : SplittingProperty p) : SplittingOnTorsionTranslatesAtEveryPrime p :=
  splittingOnTorsionTranslates_of_leafExists_atEveryPrime hQ cosetSenDataViaQuotient_holds_atEveryPrime hLf hB hT hS

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.Main

namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting

open AbsoluteGrothendieck.L0

variable {p : ℕ} [Fact p.Prime]

theorem cosetSenDataViaQuotient_holds : cosetSenDataViaQuotient p := by
  intro hp3 F S d' e' act' c' up' O hW4 hsD htM L Y C0 hC0 dA eA actA cA upA hHT q hq hqe lam mu hW
    R H0 H1 U T0 n1 cc hGal hSen m ze hze
  obtain ⟨D, ⟨hR, -, -, hT⟩, hN⟩ := torsionCosetPullback_properties hp3 F S O hW4 hsD htM L Y C0 hC0 hHT q hq hqe lam mu hW
    R H0 H1 U T0 n1 cc hGal hSen m ze hze
  exact ⟨D, ⟨hR, hT⟩, hN⟩

theorem splittingOnTorsionTranslates_of_quotientLeaf (hQ : 3 ≤ p → hodgeTateQuotientExists p) (hLf : LeafExists p) (hB : BaseStatement p) (hT : SenBundleRestrictionSplitsEmb p)
    (hS : SplittingProperty p) : SplittingOnTorsionTranslates p :=
  splittingOnTorsionTranslates_of_leafExists hQ cosetSenDataViaQuotient_holds hLf hB hT hS

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting

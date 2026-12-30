import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.Conclusion
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.QuotientLeafSplitting
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.HodgeTateQuotient.QuotientHodgeTateData


namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting
open AbsoluteGrothendieck.L0
variable {p : ℕ} [Fact p.Prime]

theorem splittingOnTorsionTranslates_of_splittingProperty_atEveryPrime (hLf : LeafExists p) (hB : LeafBaseOverGaussFieldAtEveryPrime p) (hT : SenBundleRestrictionSplitsEmb p) (hS : SplittingProperty p) :
    SplittingOnTorsionTranslatesAtEveryPrime p :=
  splittingOnTorsionTranslates_of_quotientLeaf_atEveryPrime (fun hp3 => by open AbsoluteGrothendieck.W71.HodgeTateQuotient₂ in exact hodgeTateQuotientExists_of_two_le_atEveryPrime hp3) hLf hB hT hS

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting

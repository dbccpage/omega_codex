import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.QuotientLeafSplitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HodgeTateQuotient.QuotientHodgeTateData

namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting

open AbsoluteGrothendieck.L0

variable {p : ℕ} [Fact p.Prime]

theorem splittingOnTorsionTranslates_of_splittingProperty (hLf : LeafExists p) (hB : BaseStatement p) (hT : SenBundleRestrictionSplitsEmb p) (hS : SplittingProperty p) :
    SplittingOnTorsionTranslates p :=
  splittingOnTorsionTranslates_of_quotientLeaf (fun hp3 => by open AbsoluteGrothendieck.W71.HodgeTateQuotient₂ in exact hodgeTateQuotientExists_of_three_le hp3) hLf hB hT hS

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting

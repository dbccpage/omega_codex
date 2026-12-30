import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.FrobeniusData
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.FiniteResidueField
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFields.Cardinality

noncomputable section

namespace PadicSections
namespace G

theorem numberFieldFrobeniusExists_holds : NumberFieldFrobeniusExists := by
  intro K _ _ u hu
  have hb : HE.below u ≠ ⊤ := ResidueFieldBelowCard.comap_ne_top u hu
  haveI := ValuationSubringLocalisation.fin_res (HE.below u) hb
  obtain ⟨g, h1, h2⟩ := exists_frobenius_algClosure_pow_card u 1
  exact ⟨g, h1, fun a ha => by simpa using h2 a ha⟩

end G
end PadicSections

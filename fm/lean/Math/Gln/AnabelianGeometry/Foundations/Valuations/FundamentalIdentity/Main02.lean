import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Reduction
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.SumFormula

namespace PadicSections.G

theorem fundamentalIdentity_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.E1 :=
  PadicSections.G.FundamentalIdentityReduction.e1_of fun l p _ ka K _ _ _ hB H hO s hs =>
    PadicSections.G.SumFormula₂.sum_clause l p ka K hB H hO s hs

end PadicSections.G

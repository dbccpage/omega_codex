import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.RationalSpan.Span

noncomputable section

namespace PadicSections.G.ThetaVarieties

theorem Jp_of_Cf (hCf : CurveWithFormSecondClause) : RationalSpanStatement :=
  rationalSpanStatement_of_riemannRochSpaceSpannedOver (riemannRochSpaceSpannedOver_of_coefficients hCf) expansionCoefficientsRational_holds
    (fieldOfDefinitionClause_of_span (riemannRochSpaceSpannedOver_of_coefficients hCf) (infinityRationalBaseChange_of_coefficients hCf) (functionsAreBaseCombinations_of_Cf hCf))

end PadicSections.G.ThetaVarieties

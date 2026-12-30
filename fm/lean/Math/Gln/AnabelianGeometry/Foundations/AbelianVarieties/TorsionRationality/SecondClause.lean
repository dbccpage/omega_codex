import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionRationality.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.BoundedElementsFinite

noncomputable section

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem valuationBoundedQuotients_of_nc (hNc : BoundedElementsStatement₂) : ValuationBoundedQuotients := PadicSections.G.ValuationTransfer.bounded_elements_finite_of hNc

end PadicSections.G.Mv

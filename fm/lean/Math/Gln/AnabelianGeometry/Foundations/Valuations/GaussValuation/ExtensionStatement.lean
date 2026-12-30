import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionDefs

noncomputable section

namespace PadicSections
namespace G

def ExistsRingOverGaussValuation : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z → ∃ W : ValuationSubring L, GrdGauss O z W

end G
end PadicSections

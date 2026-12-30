import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.LowerBound
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionDimension.UnitScaling

noncomputable section

namespace PadicSections
namespace K

open B V

theorem finrank_reductionSpan_eq_of_goodFamily
    (hF : ∀ (E : Type) [Field E] (O : ValuationSubring E) (F : Type) [Field F] [Algebra E F]
      (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
      (G : GoodRed E O F Fb), RDimCut_Family G) :
    RCore0_DimRed.{0} := by
  intro E _ O F _ _ Fb _ _ _ G hN L hL
  exact RDimCut_main G (finrank_reductionSpan_le G) (le_finrank_reductionSpan G) (hF E O F Fb G) (reductionSpan_unit_scaling G) hN L hL

end K
end PadicSections

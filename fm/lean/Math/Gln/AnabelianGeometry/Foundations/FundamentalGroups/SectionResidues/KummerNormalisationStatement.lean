import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionResidues.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

def CRdSixC2SecResValV3Stmt : Prop :=
  ∀ (A K Kb : Type) [Field A] [Field K] [Algebra A K] [Field Kb] (O : ValuationSubring A)
    [Algebra (IsLocalRing.ResidueField O) Kb] (S : Set (HPlace A K)), IsClosedEquicharRankOneValuedField A O →
    ∀ (R : GoodReductionWithPlaces A O K Kb S) (n : ℕ), 0 < n →
    ∀ (f : K) (H D : HDiv A K), f ≠ 0 → IsDivOf A K f (H + (n : ℤ) • D) →
    ∀ Wb : HPlace (IsLocalRing.ResidueField O) Kb,
      ∃ u : K, u ≠ 0 ∧ ∃ D1 : HDiv A K, R.Gr.A.valuation (f * u ^ n) = 1 ∧
        IsDivOf A K (f * u ^ n) (H + (n : ℤ) • D1) ∧
        ∀ P : HPlace A K, R.Gr.RedAt P Wb → D1 P = 0

end G
end PadicSections

end

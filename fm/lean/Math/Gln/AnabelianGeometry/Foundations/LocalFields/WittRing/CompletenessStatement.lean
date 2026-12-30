import Gln.AnabelianGeometry.Foundations.LocalFields.WittRing.ResidueMapStatement

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open KummerReductionSourceData

def R1c : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (X : Src K), SrcAx p X →
  ∀ om : TeichmullerMapData X.k p, IsAdditiveModMaximalIdeal om → ∀ W0 : Subring (PadicAlgCl p), WRing X om W0 →
    IsAdicComplete (Ideal.span {(p : W0)}) W0 ∧
    (∀ κ, 1 ≤ κ → Finite (TruncatedWittModel.PowerQuotientRing W0 (p : W0) κ) ∧ IsLocalRing (TruncatedWittModel.PowerQuotientRing W0 (p : W0) κ)) ∧
    (∀ (κ : ℕ) (x : W0), ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖ ↔ (p : W0) ^ κ ∣ x) ∧
    ∃ (f : ℕ) (b : Fin f → W0), ∀ x : W0,
      ∃! a : Fin f → ℤ_[p], (x : PadicAlgCl p) = ∑ i, ((a i : ℚ_[p]) : PadicAlgCl p) * (b i : PadicAlgCl p)

end Hzk
end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

def GoodOfDegreeOneFrobenius : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (l p : ℕ), l.Prime → p.Prime →
  ∀ (u : ValuationSubring (HE.Cl K)) (g : HE.GK K), u ≠ ⊤ → HE.Fr p g u 1 → ((l : ClosureResidueField u) ≠ 0) →
    p ≠ l ∧ Good p l u (GenusZeroFrobeniusCriterion.a3 K) ∧ PtNorm (GenusZeroFrobeniusCriterion.a3 K)

end G
end PadicSections

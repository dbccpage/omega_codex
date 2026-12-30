import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Statements

noncomputable section

namespace PadicSections
namespace G
namespace OpenSubgroupUniqueness

open IntermediateField

def OpenSubgroupFieldIsFunctionField : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) →
    FiniteDimensional K (SeparableFixedFieldOfSubgroup H) ∧ Algebra.IsSeparable K (SeparableFixedFieldOfSubgroup H) ∧ (SeparableFixedFieldOfSubgroup H).fixingSubgroup = H ∧
    ∃ ka' : Subfield (SeparableFixedFieldOfSubgroup H), Finite ka' ∧ B.IsFunField ka' (SeparableFixedFieldOfSubgroup H)

def UnramifiedPlaceDegreeFormula : Prop :=
  ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) →
    ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → (∀ g, HE.InertAt g u → g ∈ H) →
      ∀ (d f : ℕ) (g : HE.GK K), HE.DegIs p u d → HE.Fr p g u d → 1 ≤ f → g ^ f ∈ H →
        (∀ f', 1 ≤ f' → f' < f → g ^ f' ∉ H) →
        Nat.card (IsLocalRing.ResidueField (u.comap (algebraMap (SeparableFixedFieldOfSubgroup H) (HE.Cl K)))) = p ^ (d * f)

end OpenSubgroupUniqueness
end G
end PadicSections

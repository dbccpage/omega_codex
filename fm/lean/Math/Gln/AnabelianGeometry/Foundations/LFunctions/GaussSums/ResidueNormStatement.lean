import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def NormResidueCongruence : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ H : Subgroup (HE.GK K), IsOpen (H : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ H) →
  ∀ (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) [Finite ka'], B.IsFunField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) →
  ∀ (x : B.HPlace ka K) (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)), placeLiesOver₃ x y →
  ∀ a : OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H, y.1.valuation a = 1 →
    (∀ y' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H), placeLiesOver₃ x y' → y' ≠ y → y'.1.valuation (a - 1) < 1) →
  ∀ f : ℕ, Nat.card (IsLocalRing.ResidueField y.1) = Nat.card (IsLocalRing.ResidueField x.1) ^ f →
    y.1.valuation (algebraMap K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) (Algebra.norm K a) -
      a ^ (∑ i ∈ Finset.range f, Nat.card (IsLocalRing.ResidueField x.1) ^ i)) < 1

end FunctionFieldLFunctionRoots
end G
end PadicSections

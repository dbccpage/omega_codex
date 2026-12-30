import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.HeckeStatements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def TameCharacterReciprocity : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (M : Finset (B.HPlace ka K)) (et : HE.GK K →* (PadicAlgCl l)ˣ),
    IsOpen ((et.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ x ∈ M, HE.below w ≠ x.1) →
      ∀ i, HE.InertAt i w → et i = 1) →
    (∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ ∀ g, et g ^ n = 1) →
    ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ M, v.1.valuation (a - 1) < 1) →
      ∏ x ∈ D.support, et (frX x) ^ D x = 1

def UnramifiedCharPowerReciprocity : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (M : Finset (B.HPlace ka K)) (et : HE.GK K →* (PadicAlgCl l)ˣ), M = ∅ →
    IsOpen ((et.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ x ∈ M, HE.below w ≠ x.1) →
      ∀ i, HE.InertAt i w → et i = 1) →
    (∃ e : ℕ, ∀ g, et g ^ (p ^ e) = 1) →
    ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ M, v.1.valuation (a - 1) < 1) →
      ∏ x ∈ D.support, et (frX x) ^ D x = 1

end FunctionFieldLFunctionRoots
end G
end PadicSections

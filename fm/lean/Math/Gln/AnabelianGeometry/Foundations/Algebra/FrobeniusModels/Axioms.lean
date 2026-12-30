import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Defs

noncomputable section

namespace PadicSections
namespace G
namespace TruncatedWittModel

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

def Model.IsNonemptyWordModel (X : Model W p Sg) : Prop :=
  (∀ κ, Module.Free (PowerQuotientRing W p κ) (X.L κ) ∧ Module.Finite (PowerQuotientRing W p κ) (X.L κ) ∧
    ∃ C : Submodule (PowerQuotientRing W p κ) (X.A κ), IsCompl (X.L κ) C) ∧
  (∀ d κ, ∀ x ∈ X.L κ, X.T d κ x ∈ X.L κ) ∧
  (∀ κ (x : X.A κ), ∃ n, ∀ u : List Sg, n ≤ u.length → X.ModelWordOperator κ u x ∈ X.L κ) ∧
  (∀ κ (c : PowerQuotientRing W p (κ + 1)) (x : X.A (κ + 1)), X.ps κ (c • x) = red W p κ c • X.ps κ x) ∧
  (∀ d κ (x : X.A (κ + 1)), X.ps κ (X.T d (κ + 1) x) = X.T d κ (X.ps κ x)) ∧
  ∀ κ (u : List Sg), u ≠ [] →
    Set.MapsTo (X.ps κ) (StabOn (X.ModelWordOperator (κ + 1) u) (X.L (κ + 1)) : Set (X.A (κ + 1)))
      (StabOn (X.ModelWordOperator κ u) (X.L κ) : Set (X.A κ)) ∧
    Set.SurjOn (X.ps κ) (StabOn (X.ModelWordOperator (κ + 1) u) (X.L (κ + 1)) : Set (X.A (κ + 1)))
      (StabOn (X.ModelWordOperator κ u) (X.L κ) : Set (X.A κ)) ∧
    ∀ x ∈ StabOn (X.ModelWordOperator (κ + 1) u) (X.L (κ + 1)), X.ps κ x = 0 ↔
      ∃ y ∈ StabOn (X.ModelWordOperator (κ + 1) u) (X.L (κ + 1)),
        x = (Ideal.Quotient.mk (Ideal.span {p ^ (κ + 1)}) (p ^ κ) : PowerQuotientRing W p (κ + 1)) • y

end TruncatedWittModel
end G
end PadicSections

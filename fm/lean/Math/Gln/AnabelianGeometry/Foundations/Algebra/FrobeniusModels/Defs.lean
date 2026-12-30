import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace TruncatedWittModel

abbrev PowerQuotientRing (W : Type) [CommRing W] (p : W) (κ : ℕ) : Type := W ⧸ Ideal.span {p ^ κ}

def StabOn {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (T : Module.End R M)
    (L : Submodule R M) : Submodule R M :=
  ⨅ m : ℕ, L.map (T ^ m)

structure Model (W : Type) [CommRing W] (p : W) (Sg : Type) where
  A : ℕ → Type
  [addCommGroup₂ : ∀ κ, AddCommGroup (A κ)]
  [md : ∀ κ, Module (PowerQuotientRing W p κ) (A κ)]
  T : Sg → ∀ κ, Module.End (PowerQuotientRing W p κ) (A κ)
  L : ∀ κ, Submodule (PowerQuotientRing W p κ) (A κ)
  ps : ∀ κ, A (κ + 1) →+ A κ

attribute [instance] Model.addCommGroup₂ Model.md

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

def Model.ModelWordOperator (X : Model W p Sg) (κ : ℕ) (u : List Sg) : Module.End (PowerQuotientRing W p κ) (X.A κ) :=
  u.foldl (fun B d => X.T d κ * B) 1

def red (W : Type) [CommRing W] (p : W) (κ : ℕ) : PowerQuotientRing W p (κ + 1) →+* PowerQuotientRing W p κ :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow p (Nat.le_succ κ)))

def Model.IsWordModel (X : Model W p Sg) : Prop :=
  (∀ κ, Module.Free (PowerQuotientRing W p κ) (X.L κ) ∧ Module.Finite (PowerQuotientRing W p κ) (X.L κ) ∧
    ∃ C : Submodule (PowerQuotientRing W p κ) (X.A κ), IsCompl (X.L κ) C) ∧
  (∀ d κ, ∀ x ∈ X.L κ, X.T d κ x ∈ X.L κ) ∧
  (∀ κ (x : X.A κ), ∃ n, ∀ u : List Sg, n ≤ u.length → X.ModelWordOperator κ u x ∈ X.L κ) ∧
  (∀ κ (c : PowerQuotientRing W p (κ + 1)) (x : X.A (κ + 1)), X.ps κ (c • x) = red W p κ c • X.ps κ x) ∧
  (∀ d κ (x : X.A (κ + 1)), X.ps κ (X.T d (κ + 1) x) = X.T d κ (X.ps κ x)) ∧
  (∀ κ, ∀ x ∈ X.L (κ + 1), X.ps κ x ∈ X.L κ) ∧
  ∀ κ (u : List Sg),
    Set.SurjOn (X.ps κ) (StabOn (X.ModelWordOperator (κ + 1) u) (X.L (κ + 1)) : Set (X.A (κ + 1)))
      (StabOn (X.ModelWordOperator κ u) (X.L κ) : Set (X.A κ)) ∧
    ∀ x ∈ StabOn (X.ModelWordOperator (κ + 1) u) (X.L (κ + 1)), X.ps κ x = 0 ↔
      ∃ y ∈ StabOn (X.ModelWordOperator (κ + 1) u) (X.L (κ + 1)), x = (Ideal.Quotient.mk (Ideal.span {p ^ (κ + 1)}) (p ^ κ) : PowerQuotientRing W p (κ + 1)) • y

end TruncatedWittModel
end G
end PadicSections

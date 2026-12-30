import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Axioms

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open TruncatedWittModel

def MatrixReductionCompatibility : Prop :=
  ∀ (W : Type) [CommRing W] (p : W) (Sg Sg' : Type) (M1 : Model W p Sg) (M2 : Model W p Sg'), M2.IsNonemptyWordModel →
  ∀ (S1 : ∀ κ, Submodule (PowerQuotientRing W p κ) (M1.L κ)) (S2 : ∀ κ, Submodule (PowerQuotientRing W p κ) (M2.L κ)) (s r : ℕ)
    (b1 : ∀ κ, Module.Basis (Fin s) (PowerQuotientRing W p κ) (S1 κ)) (b2 : ∀ κ, Module.Basis (Fin r) (PowerQuotientRing W p κ) (S2 κ)),
    (∀ κ i, M2.ps κ ((b2 (κ + 1) i : M2.L (κ + 1)) : M2.A (κ + 1)) = ((b2 κ i : M2.L κ) : M2.A κ)) →
  ∀ f : ∀ κ, S1 κ →ₗ[PowerQuotientRing W p κ] S2 κ,
    (∀ κ i, M2.ps κ ((f (κ + 1) (b1 (κ + 1) i) : M2.L (κ + 1)) : M2.A (κ + 1)) =
      ((f κ (b1 κ i) : M2.L κ) : M2.A κ)) →
    ∀ κ, (LinearMap.toMatrix (b1 (κ + 1)) (b2 (κ + 1)) (f (κ + 1))).map (red W p κ) =
      LinearMap.toMatrix (b1 κ) (b2 κ) (f κ)

def IdempotentAbsorption : Prop :=
  ∀ (W : Type) [CommRing W] (p : W) (Sg : Type) (M : Model W p Sg), M.IsNonemptyWordModel → ∀ (κ : ℕ) (w : List Sg),
    w ≠ [] → ∀ e : M.L κ →ₗ[PowerQuotientRing W p κ] M.L κ, (∀ x : M.L κ, (e x : M.A κ) = M.ModelWordOperator κ w x) →
    ∀ a z : M.A κ, (∀ n, 1 ≤ n → a = (M.ModelWordOperator κ w ^ n) z) → ∃ y : M.L κ, (e y : M.A κ) = a

end Hzk
end G
end PadicSections

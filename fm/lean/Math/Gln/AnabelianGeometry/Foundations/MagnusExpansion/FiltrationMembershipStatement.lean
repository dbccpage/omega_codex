import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FreeGroupSymbols

namespace PadicSections
namespace MagnusFiltration

def MemStepIffCoeffDvd : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Type) [Finite X] (wt : X → ℕ), (∀ i, 1 ≤ wt i) →
    ∀ (F : Type) [Group F] [TopologicalSpace F] (x : X → F), IsPresented p F x ∅ →
    ∀ (k n : ℕ), k ≤ n → ∀ φ : F →* (Trunc p wt n)ˣ, IsMagnusMap p wt x n φ →
    ∀ (f : F) (P : FreeAlgebra ℤ X), RingQuot.mkRingHom (TruncRel p wt n) P =
        ((φ f : (Trunc p wt n)ˣ) : Trunc p wt n) - 1 →
      (f ∈ Step p wt x k ↔ ∀ w, (p : ℤ) ^ (k - freeMonoidWordWeight wt w) ∣ coef P w)

end MagnusFiltration
end PadicSections

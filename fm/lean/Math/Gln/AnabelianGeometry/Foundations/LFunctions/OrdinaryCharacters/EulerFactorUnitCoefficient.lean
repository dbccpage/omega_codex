import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial

def TwistedEulerProductUnitCoeff : Prop :=
  ∀ (O : Type) [CommRing O] [IsLocalRing O] (N : ℕ) (al : Fin N → O) (U : Finset (Fin N)),
    (∀ i ∈ U, IsUnit (al i)) → (∀ i ∉ U, al i ∈ IsLocalRing.maximalIdeal O) →
    ∀ (j : ℕ), 1 ≤ j → ∀ (s : ℕ) (la : Fin s → O), (∀ i, IsUnit (la i)) →
      IsUnit (((∏ i, (1 - C (al i ^ j) * X)) * ∏ i, (1 - C (la i) * X)).coeff (U.card + s))

end G
end PadicSections

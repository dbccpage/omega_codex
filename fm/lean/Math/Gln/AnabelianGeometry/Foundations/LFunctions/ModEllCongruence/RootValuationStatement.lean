import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ValuationStatement

open Polynomial

def RootValuationOfPowerDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q N s : ℕ) (LV LU C : (PadicAlgCl p)[X]), 1 ≤ N →
    (∀ z : PadicAlgCl p, C.eval z = 0 → ‖z‖ = 1) →
    LV ∣ (LU * C * (1 - (Polynomial.C (Q : PadicAlgCl p) * X) ^ N)) ^ s →
    ∀ al : PadicAlgCl p, ‖(Q : PadicAlgCl p)‖ < ‖al‖ → ‖al‖ < 1 →
      LV.eval al⁻¹ = 0 → LU.eval al⁻¹ = 0

end ValuationStatement
end G
end PadicSections

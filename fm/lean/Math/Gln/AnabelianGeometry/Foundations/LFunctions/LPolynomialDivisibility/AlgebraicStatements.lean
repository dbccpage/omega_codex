import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace LPolynomialDvdAlgebra

open Polynomial

def RootValuationOfDivisibility : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q N s : ℕ) (LV LU C : (PadicAlgCl p)[X]),
    (∀ z : PadicAlgCl p, C.eval z = 0 → ‖z‖ = 1) →
    LV ∣ LU * C * (1 - (Polynomial.C (Q : PadicAlgCl p) * X) ^ N) ^ s →
    ∀ al : PadicAlgCl p, ‖(Q : PadicAlgCl p)‖ < ‖al‖ → ‖al‖ < 1 →
      LV.eval al⁻¹ = 0 → LU.eval al⁻¹ = 0

def DivPrimes {p : ℕ} [Fact p.Prime] (G : Set (PadicAlgCl p)) (A B : (PadicAlgCl p)[X])
    (hA : (A.coeffs : Set (PadicAlgCl p)) ⊆ Subring.closure G)
    (hB : (B.coeffs : Set (PadicAlgCl p)) ⊆ Subring.closure G) : Set ℕ :=
  {l | l.Prime ∧ ∃ (F : Type) (_ : Field F), ringChar F = l ∧
    ∃ ρ : Subring.closure G →+* F,
      (A.toSubring (Subring.closure G) hA).map ρ ∣ (B.toSubring (Subring.closure G) hB).map ρ}

def DivisibilityLiftingStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Set (PadicAlgCl p)), G.Finite → (∀ g ∈ G, IsIntegral ℤ g) →
    ∀ (A B : (PadicAlgCl p)[X]) (hA : (A.coeffs : Set (PadicAlgCl p)) ⊆ Subring.closure G)
      (hB : (B.coeffs : Set (PadicAlgCl p)) ⊆ Subring.closure G), A.coeff 0 = 1 →
      (DivPrimes G A B hA hB).Infinite → A ∣ B

end LPolynomialDvdAlgebra
end G
end PadicSections

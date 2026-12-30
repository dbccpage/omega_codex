import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.Statement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def IntegralLatticeCutOutByForms : Prop :=
  ∀ (k₁ L : Type) [Field k₁] [Field L] [Algebra k₁ L] (p : ℕ) (O : ValuationSubring k₁) (z : L),
    GrdSet (k₁ := k₁) p z → ∀ U : Submodule k₁ L, FiniteDimensional k₁ U →
      (∀ x ∈ U, x ∈ adjoinIntegralClosure (k₁ := k₁) z) →
      ∃ (r : ℕ) (φ : (Fin r → k₁) ≃ₗ[k₁] U) (s e : ℕ) (Q : Fin s → MvPolynomial (Fin r) k₁),
        1 ≤ e ∧ (∀ j, (Q j).IsHomogeneous e) ∧
        (∀ t : Fin r → k₁, (∀ j, MvPolynomial.eval t (Q j) = 0) → t = 0) ∧
        ∀ t : Fin r → k₁, ((φ t : L) ∈ gaussIntegralFunctions O z ↔ ∀ j, MvPolynomial.eval t (Q j) ∈ O)

def FormsLinearBoundAttained : Prop :=
  ∀ (k₁ : Type) [Field k₁] [IsAlgClosed k₁] (O : ValuationSubring k₁) (r s e : ℕ)
    (Q : Fin s → MvPolynomial (Fin r) k₁), 1 ≤ e → (∀ j, (Q j).IsHomogeneous e) →
    (∀ t : Fin r → k₁, (∀ j, MvPolynomial.eval t (Q j) = 0) → t = 0) →
    ∀ δ : (Fin r → k₁) →ₗ[k₁] k₁,
      ∃ t₀ : Fin r → k₁, (∀ j, MvPolynomial.eval t₀ (Q j) ∈ O) ∧
        ∀ t : Fin r → k₁, (∀ j, MvPolynomial.eval t (Q j) ∈ O) → ∃ c ∈ O, δ t = c * δ t₀

theorem GrdNineAForms_attain (hF : IntegralLatticeCutOutByForms) (hM : FormsLinearBoundAttained) :
    LinearFormBoundAttained := by
  intro k₁ L _ _ _ p O z hS U hU hUA δ
  have : IsAlgClosed k₁ := hS.1
  obtain ⟨r, φ, s, e, Q, he, hQh, hQ0, hiff⟩ := hF k₁ L p O z hS U hU hUA
  obtain ⟨t₀, ht₀, hmin⟩ := hM k₁ O r s e Q he hQh hQ0 (δ ∘ₗ U.subtype ∘ₗ φ.toLinearMap)
  refine ⟨φ t₀, (φ t₀).2, (hiff t₀).2 ht₀, ?_⟩
  intro x hx hxL
  have hx' : ((φ (φ.symm ⟨x, hx⟩) : U) : L) = x := by simp
  have h1 : ∀ j, MvPolynomial.eval (φ.symm ⟨x, hx⟩) (Q j) ∈ O := by
    rw [← hiff, hx']; exact hxL
  obtain ⟨c, hc, hcx⟩ := hmin _ h1
  refine ⟨c, hc, ?_⟩
  simpa [hx'] using hcx

end G
end PadicSections

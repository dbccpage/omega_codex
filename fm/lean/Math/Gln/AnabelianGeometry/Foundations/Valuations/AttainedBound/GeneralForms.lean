import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.Forms

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def DependentFormsReduce : Prop :=
  ∀ (k₁ : Type) [Field k₁] [IsAlgClosed k₁] (O : ValuationSubring k₁) (r s e : ℕ)
    (Q : Fin (s + 1) → MvPolynomial (Fin r) k₁), 1 ≤ e → (∀ j, (Q j).IsHomogeneous e) →
    ¬ AlgebraicIndependent k₁ Q →
    ∃ Q' : Fin s → MvPolynomial (Fin r) k₁, (∀ i, (Q' i).IsHomogeneous e) ∧
      (∀ t : Fin r → k₁, (∀ i, MvPolynomial.eval t (Q' i) = 0) → ∀ j, MvPolynomial.eval t (Q j) = 0) ∧
      ∀ t : Fin r → k₁, ((∀ j, MvPolynomial.eval t (Q j) ∈ O) ↔ ∀ i, MvPolynomial.eval t (Q' i) ∈ O)

def IndependentFormsBoundAttained : Prop :=
  ∀ (k₁ : Type) [Field k₁] [IsAlgClosed k₁] (O : ValuationSubring k₁) (r s e : ℕ)
    (Q : Fin s → MvPolynomial (Fin r) k₁), 1 ≤ e → (∀ j, (Q j).IsHomogeneous e) →
    (∀ t : Fin r → k₁, (∀ j, MvPolynomial.eval t (Q j) = 0) → t = 0) →
    AlgebraicIndependent k₁ Q →
    ∀ δ : (Fin r → k₁) →ₗ[k₁] k₁,
      ∃ t₀ : Fin r → k₁, (∀ j, MvPolynomial.eval t₀ (Q j) ∈ O) ∧
        ∀ t : Fin r → k₁, (∀ j, MvPolynomial.eval t (Q j) ∈ O) → ∃ c ∈ O, δ t = c * δ t₀

theorem formsLinearBoundAttained_of_reduce_of_independent (hD : DependentFormsReduce) (hI : IndependentFormsBoundAttained) :
    FormsLinearBoundAttained := by
  intro k₁ _ _ O r s e Q he hQh hQ0 δ
  induction s with
  | zero => exact hI k₁ O r 0 e Q he hQh hQ0 (algebraicIndependent_empty_type) δ
  | succ s ih =>
    by_cases hind : AlgebraicIndependent k₁ Q
    · exact hI k₁ O r _ e Q he hQh hQ0 hind δ
    obtain ⟨Q', hQ'h, hQ'0, hiff⟩ := hD k₁ O r s e Q he hQh hind
    obtain ⟨t₀, ht₀, hmin⟩ := ih Q' hQ'h (fun t ht => hQ0 t (hQ'0 t ht))
    exact ⟨t₀, (hiff t₀).2 ht₀, fun t ht => hmin t ((hiff t).1 ht)⟩

end G
end PadicSections

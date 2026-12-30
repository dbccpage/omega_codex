import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.GeneralForms

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def LinearFormMonicEquationOverForms : Prop :=
  ∀ (k₁ : Type) [Field k₁] [IsAlgClosed k₁] (r s e : ℕ)
    (Q : Fin s → MvPolynomial (Fin r) k₁), 1 ≤ e → (∀ j, (Q j).IsHomogeneous e) →
    (∀ t : Fin r → k₁, (∀ j, MvPolynomial.eval t (Q j) = 0) → t = 0) →
    AlgebraicIndependent k₁ Q → ∀ δ : (Fin r → k₁) →ₗ[k₁] k₁,
    ∃ (m : ℕ) (b : Fin m → MvPolynomial (Fin s) k₁),
      (∀ t : Fin r → k₁, δ t ^ m +
          ∑ i, MvPolynomial.eval (fun j => MvPolynomial.eval t (Q j)) (b i) * δ t ^ (i : ℕ) = 0) ∧
      ∀ (y : Fin s → k₁) (ρ : k₁), ρ ^ m + ∑ i, MvPolynomial.eval y (b i) * ρ ^ (i : ℕ) = 0 →
        ∃ t : Fin r → k₁, (∀ j, MvPolynomial.eval t (Q j) = y j) ∧ δ t = ρ

def MonicFamilyExtremalRoot : Prop :=
  ∀ (k₁ : Type) [Field k₁] [IsAlgClosed k₁] (O : ValuationSubring k₁) (s m : ℕ)
    (b : Fin m → MvPolynomial (Fin s) k₁), 1 ≤ m →
    ∃ y : Fin s → k₁, (∀ j, y j ∈ O) ∧ ∃ ρ : k₁,
      ρ ^ m + ∑ i, MvPolynomial.eval y (b i) * ρ ^ (i : ℕ) = 0 ∧
      ∀ y' : Fin s → k₁, (∀ j, y' j ∈ O) → ∀ ρ' : k₁,
        ρ' ^ m + ∑ i, MvPolynomial.eval y' (b i) * ρ' ^ (i : ℕ) = 0 →
        O.valuation ρ' ≤ O.valuation ρ

theorem independentFormsBoundAttained_of_monic_equation (hL : LinearFormMonicEquationOverForms) (hR : MonicFamilyExtremalRoot) :
    IndependentFormsBoundAttained := by
  intro k₁ _ _ O r s e Q he hQh hQ0 hind δ
  obtain ⟨m, b, hrel, hlift⟩ := hL k₁ r s e Q he hQh hQ0 hind δ
  have hm : 1 ≤ m := by
    by_contra h
    have h0 : m = 0 := by omega
    subst h0
    simpa using hrel 0
  obtain ⟨y, hyO, ρ, hρ, hmax⟩ := hR k₁ O s m b hm
  obtain ⟨t₀, ht₀, hδ₀⟩ := hlift y ρ hρ
  refine ⟨t₀, fun j => by rw [ht₀ j]; exact hyO j, ?_⟩
  intro t ht
  have hv := hmax (fun j => MvPolynomial.eval t (Q j)) ht (δ t) (hrel t)
  by_cases hρ0 : ρ = 0
  · refine ⟨0, O.zero_mem, ?_⟩
    rw [hρ0, map_zero] at hv
    rw [zero_mul]
    exact (map_eq_zero _).1 (le_antisymm hv zero_le)
  · refine ⟨δ t / ρ, ?_, ?_⟩
    · rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hδ₀ ▸ hv) zero_le
    · rw [hδ₀, div_mul_cancel₀ _ hρ0]

end G
end PadicSections

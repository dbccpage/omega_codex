import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.HodgeFamilies.Statement

open Matrix MvPolynomial Filter Topology Complex

noncomputable section
namespace MumfordTateTateForms.AH
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.AE (U o Hol Pv)
open MumfordTateTateForms.Q (md)
open MumfordTateTateForms.T (Over Frob)
variable {m n k l : ℕ}

open MumfordTateTateForms.AE (Sz Free)
def Frac : Prop := MumfordTateTateForms.AH.All fun {m n k l Δ} T => ∀ (x : UniversalCover₂ Δ.x) (u : Fin n → ℤ), Δ.Hdg (u ·) x → ∀ c r : ℕ, ∃ C : ℕ, ∃ O ∈ 𝓝 x, ∀ C' : ℕ,
  ∀ᶠ τ : ℕ in atTop, ∀ (ϱ : ℝ) (a e : ℕ) (b : Fin e → ℂ), ∀ x' ∈ O, e ≤ c → τ ≤ l ^ a → l ^ a ≤ τ ^ c → (τ : ℝ) ^ C ≤ ϱ → ϱ ≤ τ ^ C' →
    AlgebraicIndependent ℚ b → ‖b‖ ≤ τ ^ c → Free b (τ ^ C) ϱ → ‖x'.1.1 - x.1.1‖ ≤ Real.exp (-ϱ ^ C) →
    (∀ i : Option (Option (Fin m)), ∃ P : Polynomial (MvPolynomial (Fin e) ℤ), P ≠ 0 ∧ P.natDegree ≤ τ ^ c ∧ (∀ j, Sz (P.coeff j) (τ ^ c)) ∧
      P.eval₂ (MvPolynomial.aeval b).toRingHom (i.elim (MvPolynomial.aeval x'.1.1 Δ.s)⁻¹ x'.1.1) = 0) →
    ∀ σ : ℂ ≃+* ℂ, σ Complex.I = Complex.I → σ ∘ b = b → σ ∘ x'.1.1 = x'.1.1 → ∀ i, ∃ p q : ℤ, q ≠ 0 ∧ |p| ^ r ≤ l ^ a ∧ |q| ^ r ≤ l ^ a ∧
      q * ((fun i => (u i : ZMod (l ^ (2 * a)))) ᵥ* (T.γ (2 * a) σ x' x').1.1) i = T.χ (2 * a) σ ^ k * p

end MumfordTateTateForms.AH

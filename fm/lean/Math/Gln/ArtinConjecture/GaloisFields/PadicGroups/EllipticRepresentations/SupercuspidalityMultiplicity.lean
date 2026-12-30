import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.EllipticPrimeRank
open LocalCorrespondence LocalCorrespondence.LF
def EllipticSupercuspidalAllRanks : Prop := ∀ n : ℕ, 1 ≤ n → ∀ (x : LocalCorrespondence.LF) (e : ℕ) (σ : Irr x n), Ell e σ → σ.SC
def EllipticMultiplicityCount : Prop := ∀ n : ℕ, 1 ≤ n → ∀ x : LocalCorrespondence.LF, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ (∀ (e : ℕ) (σ : Irr x n), Ell e σ →
  (∀ (ϖ : x.Kˣ) (ψ₀ : AddChar (LocalResidueField₂ x) ℂ) (β : Matrix (Fin n) (Fin n) (LocalResidueField₂ x)), RamanujanSelberg.Unif x.v ϖ → ψ₀ ≠ 1 →
    Irreducible β.charpoly → mult e ϖ ψ₀ β σ = 0 ∨
      (c * (x.q : ℝ) ^ (e * n * (n - 1) / 2 : ℝ) ≤ mult e ϖ ψ₀ β σ ∧
        (mult e ϖ ψ₀ β σ : ℝ) ≤ C * (x.q : ℝ) ^ (e * n * (n - 1) / 2 : ℝ)))) ∧
  ∀ (e : ℕ) (ϖ : x.Kˣ) (z : ℂˣ) (m : ℕ) (τ : Fin m → Irr x n) (ω : Fin m → (x.Kˣ →* ℂˣ)), RamanujanSelberg.Unif x.v ϖ →
    (∀ i, Ell e (τ i) ∧ (τ i).IsCentralCharacter (ω i) ∧ ω i ϖ = z) →
    (∀ i j, (τ i).Iso (τ j) → i = j) → (m : ℝ) ≤ C * (x.q : ℝ) ^ (e * n)
def E1J : Prop := EllipticSupercuspidalAllRanks → EllipticMultiplicityCount → E1
end ArtinGalois.EllipticPrimeRank

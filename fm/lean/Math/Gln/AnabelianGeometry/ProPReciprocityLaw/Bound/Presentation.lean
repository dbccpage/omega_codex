import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Approximation

set_option autoImplicit false

open Filter NumberField

namespace MainClauses.AnabelianReciprocity.ProP.Bound

def HasWeight {σ R : Type} [Fintype σ] [CommRing R] (t : σ → R) (H : ℕ) (α : R) : Prop :=
  ∃ P : Polynomial (MvPolynomial σ ℤ), P.Monic ∧
    P.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom R) t) α = 0 ∧
    ∀ (u : σ → ℂ) (z : ℂ), P.eval₂ (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) u) z = 0 →
      ‖z‖ ≤ (2 + ‖u‖) ^ H

variable {p : ℕ} [Fact p.Prime] {K X : Type} [Field K]

structure Presentation (io : K →+* ℂ_[p]) (V : Subring ℂ_[p]) (H N ρ : ℕ)
    (ψ : Bool → X → ℂ_[p]) where
  rank : ℕ
  basis : Bool → Fin rank → ℂ_[p]
  denominator : ℂ_[p]
  boundary : Finset (Fin rank)
  matrix : X → Matrix (Fin rank) (Fin rank) (𝓞 K)
  rank_pos : 0 < rank
  rank_le : rank ≤ N
  card_boundary : H * boundary.card ≤ rank
  basis_mem : ∀ i a, basis i a ∈ V
  denominator_mem : denominator ∈ V
  le_norm_denominator : ((p : ℝ) ^ ρ)⁻¹ ≤ ‖denominator‖
  house_le : ∀ x a' a (σ : K →+* ℂ), ‖σ (matrix x a' a)‖ ≤ Real.exp H
  mul_basis : ∀ i x, ∀ a ∉ boundary,
    denominator * ψ i x * basis i a = ∑ a', io (matrix x a' a) * basis i a'
  le_norm_sum : ∀ i (c : Fin rank → 𝓞 K), c ≠ 0 →
    (∀ a (σ : K →+* ℂ), ‖σ (c a)‖ ≤ Real.exp ((H : ℝ) ^ 4)) →
    ((p : ℝ) ^ ρ)⁻¹ ≤ ‖∑ a, io (c a) * basis i a‖

def fixing {σ : Type} (io : K →+* ℂ_[p]) (t : σ → ℂ_[p]) : Set (ℂ_[p] ≃+* ℂ_[p]) :=
  {τ | (∀ y, τ (io y) = io y) ∧ ∀ i, τ (t i) = t i}

def ExistsPresentation : Prop :=
  ∀ d : ℕ, ∃ a : ℕ, ∀ (K : Type) [Field K] [NumberField K], ∀ᶠ H : ℕ in atTop,
    ∀ (p : ℕ) [Fact p.Prime] (io : K →+* ℂ_[p]) (σ X : Type) [Fintype σ] [Finite X]
      (t : σ → ℂ_[p]) (ρ : ℕ) (ψ : X → ℂ_[p]) (V : Subring ℂ_[p]), ∀ τ ∈ fixing io t,
      Fintype.card σ ≤ d → AlgebraicIndependent ℚ t → IsFree t (H ^ a) ρ →
      (∀ i, ‖t i‖ ≤ 1 ∧ t i ∈ V) → (∀ y : 𝓞 K, io y ∈ V) →
      (∀ x, HasWeight t H (ψ x) ∧ ψ x ∈ V ∧ τ (ψ x) ∈ V) →
      ((fun τ' : ℂ_[p] ≃+* ℂ_[p] => ⇑τ' ∘ ψ) '' fixing io t).encard ≤ H →
      ∃ H' ∈ Set.Icc H (H ^ a),
        Nonempty (Presentation io V H' (H ^ a) ρ fun i x => cond i (τ (ψ x)) (ψ x))

end MainClauses.AnabelianReciprocity.ProP.Bound

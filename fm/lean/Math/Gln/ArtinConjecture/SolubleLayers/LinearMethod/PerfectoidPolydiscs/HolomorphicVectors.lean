import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.HolomorphicSections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.SectionsAndCoordinates
noncomputable section
namespace ArtinSoluble.L.BerkovichSpaces
open Loc Blk Chars
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

def IsFrame {𝔈 : Curve p} {F : Model 𝔈 K} (Λ : Legs F) (Fr : Frame K) : Prop := ∀ σ τ, Fr.per σ τ = Λ.coord τ τ (Λ.t σ)

structure Good (n : ℕ) (m : ℤ) (χ : Chars Kˣ ℂ_[p]) : Prop where
  isAlg : IsAlg χ
  pos : ∀ σ, 1 ≤ m + integerWeights χ σ
  far : ∃ u : Kˣ, ‖(u : K)‖ = 1 ∧ sm χ u ^ n ≠ 1

variable {N : ℕ} (a : ℕ) {A V : Type} [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A]
  [CompleteSpace A] [NormedAlgebra ℂ_[p] A] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] (β : Fin N → Kˣ →ₜ* Aˣ)

def Clear (χ : Chars Kˣ ℂ_[p]) : Prop :=
  (∀ k, Off (twist (β k) (.id _) χ)) ∧ ∀ e : Fin N → ℕ, e ≠ 0 → (∀ k, e k ≤ 2 ^ (N * a)) → AvoidsH2Collisions (∏ k, twist (β k) (.id _) χ ^ e k)

variable (V) in
abbrev Transfer : Type :=
  ∀ χ : Chars Kˣ ℂ_[p], (V →ₗ[ℂ_[p]] A) → MultilinearMap A (fun j : Fin N × Fin a => H (twist (β j.1) (.id _) χ)) A

variable {a β} in
structure Interpolates (S : Chars Kˣ ℂ_[p] → Set V) (forms : Chars Kˣ ℂ_[p] → Set (V →ₗ[ℂ_[p]] A)) (z : Transfer a V β) : Prop where
  alt : ∀ χ, Clear a β χ → ∀ Z ∈ forms χ, ∀ (x : ∀ j : Fin N × Fin a, H (twist (β j.1) (.id _) χ)) k i i', i ≠ i' →
    x (k, i) = x (k, i') → z χ Z x = 0
  hol : ∀ χ, Clear a β χ → ∀ U, Affinoid U → χ ∈ U → ∃ g : Chars Kˣ ℂ_[p] → ℂ_[p], Approx U g ∧ g χ ≠ 0 ∧
    ∀ s : ∀ (j : Fin N × Fin a) ψ, H (twist (β j.1) (.id _) ψ), (∀ j, IsSec (monomials Kˣ ℂ_[p]) U (s j)) →
      ∃ (n : ℕ) (r : Fin n → A) (t : Fin n → Chars Kˣ ℂ_[p] → V), (∀ k, Approx U (t k)) ∧ ∀ ψ ∈ U,
        (∀ k, t k ψ ∈ S ψ) ∧ ∀ Z ∈ forms ψ, g ψ • z ψ Z (s · ψ) = ∑ k, r k * Z (t k ψ)
end ArtinSoluble.L.BerkovichSpaces

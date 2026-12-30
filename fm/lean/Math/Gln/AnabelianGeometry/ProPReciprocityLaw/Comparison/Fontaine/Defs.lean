import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Steps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
open Matrix Family ProP.Count

variable {g : ℕ} (p : ℕ) [Fact p.Prime]

def action (Ω : Mat g ℂ) (σ : ℂ ≃+* ℂ) : Mat (g + g) ℂ_[p] :=
  (tate p Ω σ).map fun x => algebraMap ℚ_[p] ℂ_[p] x

structure PeriodAlgebra (H : Subgroup (ℂ ≃+* ℂ)) (τ : ℂ ≃+* ℂ) (B : Type) [CommRing B]
    [Algebra ℂ_[p] B] where
  θ : B →ₐ[ℂ_[p]] ℂ_[p]
  gal : (ℂ ≃+* ℂ) → B →ₐ[ℂ_[p]] B
  t : B
  χ : (ℂ ≃+* ℂ) →* ℂ_[p]ˣ
  G : Submonoid (ℂ ≃+* ℂ)
  mem : τ ∈ G
  mem_of_mem : ∀ σ ∈ H, σ ∈ G
  conj_mem : ∀ σ ∈ H, ∀ i : ℕ, (τ ^ i)⁻¹ * σ * τ ^ i ∈ H
  gal_mul : ∀ σ ∈ G, ∀ σ' ∈ G, ∀ b, gal (σ * σ') b = gal σ (gal σ' b)
  gal_t : ∀ σ ∈ G, gal σ t = (χ σ : ℂ_[p]) • t
  isRegular_t : IsRegular t
  sq_notMem : t ^ 2 ∉ RingHom.ker θ ^ 3
  eq_smul_sq : ∀ b, (∀ σ ∈ H, gal σ b = (χ σ : ℂ_[p]) ^ 2 • b) → ∃ c : ℂ_[p], b = c • t ^ 2

variable {p} (ι : ℂ ≃+* ℂ_[p]) (Ω : Mat g ℂ) (e : ℕ) (f : ℕ → Mat (g + g) ℂ)

structure IsPeriodMatrixOn {H : Subgroup (ℂ ≃+* ℂ)} {τ : ℂ ≃+* ℂ} {B : Type} [CommRing B]
    [Algebra ℂ_[p] B] (P : PeriodAlgebra p H τ B) (S : Finset (Mat (g + g) ℤ))
    (W : Submodule ℂ_[p] (Fin (g + g) → ℂ_[p])) (M : Mat (g + g) B) : Prop where
  isConjugate : ∀ σ ∈ H, IsConjugate σ Ω Ω
  action_mem : ∀ σ ∈ H, ∀ v ∈ W, action p Ω σ *ᵥ v ∈ W
  commutator_mem : ∀ σ ∈ H, ∀ σ' ∈ H, ∀ v,
    (action p Ω σ * action p Ω σ' - action p Ω σ' * action p Ω σ) *ᵥ v ∈ W
  legendre : ∃ c : ℂ_[p], c ≠ 0 ∧ ∀ v ∈ W, ∀ w ∈ W,
    algebraMap ℂ_[p] B ∘ v ⬝ᵥ (Mᵀ * riemannForm B g * M - (c • P.t) • riemannForm B g) *ᵥ
      algebraMap ℂ_[p] B ∘ w = 0
  gal : ∀ σ ∈ H, ∀ v ∈ W,
    (M.map (P.gal σ) - M * (action p Ω σ).map (algebraMap ℂ_[p] B)) *ᵥ algebraMap ℂ_[p] B ∘ v = 0
  natural : ∀ φ ∈ S, ∀ v ∈ W,
    (M * φ.map (Int.cast : ℤ → B) - φ.map (Int.cast : ℤ → B) * M) *ᵥ algebraMap ℂ_[p] B ∘ v = 0
  hodge : ∀ k ≤ e, ∀ v ∈ W, ((firstKind (f k)).map ι * (M.map (P.gal (τ ^ k))).map P.θ) *ᵥ v = 0

def HasPeriodMatrices (τ : ℂ ≃+* ℂ) : Prop :=
  ∀ N ∈ decomposition ι, ∀ S : Finset (Mat (g + g) ℤ), (∀ φ ∈ S, IsHom Ω Ω φ) →
    ∃ (H : Subgroup (ℂ ≃+* ℂ)) (B : Type) (_ : CommRing B) (_ : Algebra ℂ_[p] B)
      (P : PeriodAlgebra p H τ B) (W : Submodule ℂ_[p] (Fin (g + g) → ℂ_[p])) (M : Mat (g + g) B),
      (H : Set (ℂ ≃+* ℂ)) ∈ decomposition ι ∧ (H : Set (ℂ ≃+* ℂ)) ⊆ N ∧
        IsPeriodMatrixOn ι Ω e f P S W M

end MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine

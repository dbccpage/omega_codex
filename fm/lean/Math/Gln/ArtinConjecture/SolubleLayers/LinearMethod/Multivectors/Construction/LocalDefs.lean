import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.MultivectorDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.Defs
noncomputable section
namespace ArtinSoluble.L.Multivectors
open Filter Topology Chars Loc
open Blk (H twist IsSec Frame)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (W : Basic)

def weightFactorial₂ (t : Bool) (χ : Chars Kˣ ℂ_[p]) : ℕ := ∏ σ ∈ cmType K t, W.fac (integerWeights χ σ)

def Wild (m : ℕ) (χ : Chars Kˣ ℂ_[p]) : Prop := ∃ u : Kˣ, ‖(u : K)‖ = 1 ∧ sm χ u ^ m ≠ 1

section
variable {R : Type} [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] {N : ℕ}

abbrev Multi₁ (δ : Fin N → Kˣ →ₜ* Rˣ) : Type := MultilinearMap R (fun a : Fin N × Fin (half K) => H (δ a.1)) R

def Alt₁ {δ : Fin N → Kˣ →ₜ* Rˣ} (z : Multi₁ δ) : Prop :=
  ∀ (x : ∀ a : Fin N × Fin (half K), H (δ a.1)) i j j', j ≠ j' → x (i, j) = x (i, j') → z x = 0

abbrev blk₁ [NormedAlgebra ℂ_[p] R] (η : Kˣ →ₜ* Rˣ) (χ : Chars Kˣ ℂ_[p]) : Kˣ →ₜ* Rˣ := twist (η * (∏ σ : Emb p K, Blk.emb R σ) ^ W.top) (.id _) χ

end

variable {W} (F : Model 𝔈 K) (𝒱 : Weight W.N) (Fr : Frame K)

def Lands : Prop :=
  ∀ (R : Type) [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormedAlgebra ℂ_[p] R] [IsScalarTower (PadicAlgCl p) ℂ_[p] R]
  [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R] [FiniteDimensional ℂ_[p] R] [IsLocalRing R]
    (Λ : Line K W.N) (η : Fin W.N → Kˣ →ₜ* Rˣ) ω, Λ.IsSph (fun i => (η i).toMonoidHom) ω → Generic (fun i => (η i).toMonoidHom) →
    ∃ m > 0, ∃ (lam : Bool → Rˣ) (z : ∀ χ : Chars Kˣ ℂ_[p], (EndValuedBanachSpace F 𝒱 →ₗ[ℂ_[p]] R) → Multi₁ fun i => blk₁ W (η i) χ),
      ∀ χ, Good (fun i => blk₁ W (η i) χ) →
        (∀ ℓ : EndValuedBanachSpace F 𝒱 →ₗ[ℂ_[p]] R, Λ.IsForm χ ω ℓ → Alt₁ (z χ ℓ) ∧ ∀ t, High W.top χ → Wild m χ →
          ℓ (Λ.t F 𝒱 t χ) = lam t * weightFactorial₂ W t χ * z χ ℓ fun a => Fr.exp _ (enum K t a.2)) ∧
        ∀ U, Affinoid U → χ ∈ U → ∃ g : Chars Kˣ ℂ_[p] → ℂ_[p], Approx U g ∧ g χ ≠ 0 ∧
          ∀ s : ∀ (a : Fin W.N × Fin (half K)) ψ, H (blk₁ W (η a.1) ψ), (∀ a, IsSec (monomials Kˣ ℂ_[p]) U (s a)) →
            ∃ (n : ℕ) (r : Fin n → R) (t : Fin n → Chars Kˣ ℂ_[p] → EndValuedBanachSpace F 𝒱), (∀ k, Approx U (t k)) ∧ ∀ ψ ∈ U,
              (∀ k, Λ.Has ψ (t k ψ)) ∧ ∀ ℓ : EndValuedBanachSpace F 𝒱 →ₗ[ℂ_[p]] R, Λ.IsForm ψ ω ℓ → g ψ • z ψ ℓ (s · ψ) = ∑ k, r k * ℓ (t k ψ)

variable (W) in
def Balanced (u : Vec.Scalars K) (Bd : Blk.Bd Fr) : Prop :=
  (∃ ζ : K, IsPrimitiveRoot ζ p) → ∀ (C A : Type) [NontriviallyNormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing A] [NormedAlgebra (PadicAlgCl p) A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra C A]
  [IsAlgClosed C] [FiniteDimensional C A] [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower (PadicAlgCl p) C A]
    (η : Fin W.N → Kˣ →ₜ* Aˣ) (ϰ : (Z2 p)ˣ →* ℂ_[p]ˣ), (∀ i, IsLocallyConstant (η i)) →
    (∀ a, ∏ i, (η i (a.map (Vec.ofUnramifiedQuadraticIntegers F).toMonoidHom) : A) = algebraMap ℂ_[p] A (ϰ a)) →
    ∃ (b : Chars Kˣ C → C) (s : Bool → ℕ → Chars Kˣ ℂ_[p] → A), Hol b ∧ (∀ χ, b χ ≠ 0) ∧
      (∀ t n χ χ', (∀ a : Kˣ, ‖(a : K)‖ = 1 → χ a = χ' a) → s t n χ = s t n χ') ∧ ∀ᶠ x in Vec.far 𝔈 K, High W.top x.χ →
      (∀ (a : Kˣ) (k : ℕ), ¬ p ∣ k → a ^ k = 1 → x.χ a = 1 ∧ ∀ i, η i a = 1) →
      ∏ t, s t x.n x.χ = algebraMap ℂ_[p] A (W.P p x.χ) ∧ ∀ t (z : Multi₁ fun i => blk₁ W (η i) x.χ), Alt₁ z →
        b (up C x.χ) • u t ϰ x.n x.χ • (∏ i, (x.χ Blk.primeUnit₂ : ℂ_[p]) • (η i Blk.primeUnit₂ : A)) ^ (x.n / 2) *
          z (fun a => Bd.h _ (enum K t a.2)) = s t x.n x.χ * weightFactorial₂ W t x.χ * z fun a => Fr.exp _ (enum K t a.2)

end ArtinSoluble.L.Multivectors

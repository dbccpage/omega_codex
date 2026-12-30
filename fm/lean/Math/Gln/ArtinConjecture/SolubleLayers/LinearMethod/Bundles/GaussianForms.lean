import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Defs
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Charts Matrix

variable {ι ρ B R K : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [CommRing R] [Field K]

def Bal (β : ρ → B) : Type := {a : ρ → ρ ⊕ ρ // ∀ i, (a i).elim β β = β i}

def minor (M : Matrix (ι ⊕ ι) (ι ⊕ ρ) R) (N : Matrix (ρ ⊕ ρ) (ι ⊕ ρ) R) (J : Finset ι) (a : ρ → ρ ⊕ ρ) : R :=
  (fromRows (M.submatrix (sel J) id) (N.submatrix a id)).det

def IsGauss (β : ρ → B) (z : Finset ι → (ρ → ρ ⊕ ρ) → R) : Prop := ∀ P : MvPolynomial (Finset ι × Bal β) ℤ,
  (∀ (A : Type) [CommRing A] (M : Matrix _ _ A) N, P.aeval (fun k => minor M N k.1 k.2.1) = 0) → P.aeval (fun k => z k.1 k.2.1) = 0

def Cuts (β : ρ → B) (z : Finset ι → (ρ → ρ ⊕ ρ) → R) (δ : R) (A : Bool → Finset ι → R) : Prop :=
  ∃ h : Bool → Matrix ρ (ρ ⊕ ρ) R, (∀ t i k, k.elim β β ≠ β i → h t i k = 0) ∧ δ * (fromRows (h true) (h false)).det = 1 ∧
    ∀ t J, A t J = ∑ a, (∏ i, h t i (a i)) * z J a

structure HolUpTo (ℋ : Subring K) (P : K) (r : ℕ) (A : Bool → Finset ι → K) (w : Pair ι K) : Prop extends IsPair r A w where
  conj : ∀ σ : K ≃+* K, (∀ x ∈ ℋ, σ x = x) → ∃ w', IsPair r A w' ∧ ∀ X, Fits r X → tensor w' X = σ ∘ tensor w X
  null : ∀ V : ValuationSubring K, ℋ ≤ V.toSubring → ∃ d : ι → K, (∀ z, d z ≠ 0) ∧
    ∀ X, Fits r X → ∀ a, P * (monomialTensorAction id (Sum.elim d d) (tensor w X) a / (∏ z, d z) ^ 2) ∈ V

end ArtinSoluble.L.LagrangianBundles

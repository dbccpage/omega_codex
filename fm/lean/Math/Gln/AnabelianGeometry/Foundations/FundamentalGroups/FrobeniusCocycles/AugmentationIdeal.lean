import Mathlib

noncomputable section

namespace PadicSections.G.Kal

open Matrix TensorProduct Polynomial Module Kronecker

def Good {k Γ N : Type} [Field k] [Group Γ] [AddCommGroup N] [Module k N] (R : Representation k Γ N) : Prop :=
  ∃ r : Γ →₀ k, (r.sum fun _ x => x) = 0 ∧ (r.sum fun γ x => x • R γ) = 1

def AugmentationIdealRepresentationProperty : Prop := ∀ (k Γ N : Type) [Field k] [Group Γ] [AddCommGroup N] [Module k N] [FiniteDimensional k N] (R : Representation k Γ N),
  ¬ Good R → ∃ S' S : Submodule k N, S' < S ∧ (∀ γ, ∀ m ∈ S', R γ m ∈ S') ∧ (∀ m, m ∈ S ↔ ∀ γ, R γ m - m ∈ S') ∧
    ∀ (τ : k ≃+* k) (θ : N ≃+ N) (κ : Γ ≃ Γ), (∀ x m, θ (x • m) = τ x • θ m) → (∀ γ m, θ (R γ m) = R (κ γ) (θ m)) →
      ∀ m, (θ m ∈ S' ↔ m ∈ S') ∧ (θ m ∈ S ↔ m ∈ S)
def NoSubquotientMapOntoQuotient : Prop := ∀ (k Γ I : Type) [Field k] [Group Γ] [Fintype I] (P : I → Type) (W N Q : Type) [∀ i, AddCommGroup (P i)] [∀ i, Module k (P i)]
    [AddCommGroup W] [Module k W] [AddCommGroup N] [Module k N] [AddCommGroup Q] [Module k Q] (RP : ∀ i, Representation k Γ (P i))
    (RW : Representation k Γ W) (RN : Representation k Γ N) (RQ : Representation k Γ Q), (∀ i, Good ((RP i).linHom RW)) →
  ∀ (j : N →ₗ[k] ((i : I) → P i)) (q : W →ₗ[k] Q) (f : N →ₗ[k] Q), Function.Injective j → Function.Surjective q →
    (∀ γ n i, j (RN γ n) i = RP i γ (j n i)) → (∀ γ w, q (RW γ w) = RQ γ (q w)) → (∀ γ n, f (RN γ n) = RQ γ (f n)) → f = 0
variable {k : Type} [Field k] {n : Fin 4 → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
abbrev ProductIndexedMatrix (k : Type) (n : Fin 4 → Type) : Type := Matrix (n 0 × n 1) (n 2 × n 3) k
def dB (X : ∀ i, Matrix (n i) (n i) k) (Y : ProductIndexedMatrix k n) : ProductIndexedMatrix k n := (X 0 ⊗ₖ 1 + 1 ⊗ₖ X 1) * Y - Y * (X 2 ⊗ₖ 1 + 1 ⊗ₖ X 3)
def gB (x : ∀ i, Matrix (n i) (n i) k) (Y : ProductIndexedMatrix k n) : ProductIndexedMatrix k n := (x 0 ⊗ₖ x 1) * Y * (x 2 ⊗ₖ x 3)⁻¹
def ActsByScalarModuloSpan (S' S : Set (ProductIndexedMatrix k n)) (X : ∀ i, Matrix (n i) (n i) k) (μ : k) : Prop :=
  (∀ Y ∈ S', dB X Y ∈ Submodule.span k S') ∧ ∀ Y ∈ S, dB X Y - μ • Y ∈ Submodule.span k S'
def ReplicaNilpotenceCriterion : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n : Fin 4 → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (x : ∀ i, Matrix (n i) (n i) k) (S' S : Set (ProductIndexedMatrix k n)) (la : k → k), ∃ y : ∀ i, Matrix (n i) (n i) k,
  (∀ i, (y i).trace = ((x i).charpoly.roots.map la).sum ∧ (x i * y i).trace = ((x i).charpoly.roots.map fun z => z * la z).sum ∧
    ((∀ z ∈ (x i).charpoly.roots, la z = 0) → y i = 0)) ∧ ((∀ a b, la (a + b) = la a + la b) → ∀ μ, ActsByScalarModuloSpan S' S x μ → ActsByScalarModuloSpan S' S y (la μ)) ∧
  ((∀ a b, a ≠ 0 → b ≠ 0 → la (a * b) = la a + la b) → (∀ i, (x i).det ≠ 0) → (∀ Y ∈ S', gB x Y ∈ Submodule.span k S') →
    (∀ Y ∈ S, gB x Y - Y ∈ Submodule.span k S') → ActsByScalarModuloSpan S' S y 0)
def RationalFormSumVanishing : Prop := ∀ (k : Type) [Field k] [CharZero k] (s : Multiset k), (∀ la : k →ₗ[ℚ] ℚ, (s.map fun z => z * (la z : k)).sum = 0) → ∀ z ∈ s, z = 0
def SemilinearMatrixActionProperty : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] (n : Fin 4 → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (J : Set (Fin 4)) (d : ℕ) (Γ : Type) (τ : Γ → k ≃+* k) (a : Γ → ∀ i, Matrix (n i) (n i) k) (S' S : Submodule k (ProductIndexedMatrix k n)), S' < S →
  (∀ γ i, (a γ i).det ≠ 0) → (∀ γ Y, (gB (a γ) (Y.map (τ γ)) ∈ S' ↔ Y ∈ S') ∧ (gB (a γ) (Y.map (τ γ)) ∈ S ↔ Y ∈ S)) →
  (∀ i ∈ J, Fintype.card (n i) = d ∧ (∀ N : Submodule k (n i → k), (∀ γ, ∀ m ∈ N, a γ i *ᵥ (τ γ ∘ m) ∈ N) → N = ⊥ ∨ N = ⊤) ∧
    ∀ Z : Matrix (n i) (n i) k, (∀ γ, a γ i * Z.map (τ γ) = Z * a γ i) → ∃ c : k, Z = c • 1) →
  ∀ (X : ∀ i, Matrix (n i) (n i) Ω) (μ : Ω), (∀ i ∉ J, X i = 0) →
    ActsByScalarModuloSpan ((fun Y : ProductIndexedMatrix k n => (Y.map (algebraMap k Ω) : ProductIndexedMatrix Ω n)) '' S') ((fun Y : ProductIndexedMatrix k n => (Y.map (algebraMap k Ω) : ProductIndexedMatrix Ω n)) '' S) X μ → d * μ = (X 0).trace + (X 1).trace - (X 2).trace - (X 3).trace
def SemilinearMatrixActionReduction : Prop := ReplicaNilpotenceCriterion → RationalFormSumVanishing → SemilinearMatrixActionProperty

end PadicSections.G.Kal

import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.LinearSystemBaseChange

noncomputable section

namespace PadicSections.G.Kal

open Matrix TensorProduct Polynomial Module Kronecker

def BlockMatrixSystemProperty : Prop := ∀ (k : Type) [Field k] [CharZero k] (n : Fin 4 → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
    (J : Set (Fin 4)) (d : ℕ) (Γ : Type) (τ : Γ → k ≃+* k) (a : Γ → ∀ i, Matrix (n i) (n i) k) (S' S : Submodule k (ProductIndexedMatrix k n)), S' < S →
  (∀ γ i, (a γ i).det ≠ 0) → (∀ γ Y, (gB (a γ) (Y.map (τ γ)) ∈ S' ↔ Y ∈ S') ∧ (gB (a γ) (Y.map (τ γ)) ∈ S ↔ Y ∈ S)) →
  (∀ i ∈ J, Fintype.card (n i) = d ∧ (∀ N : Submodule k (n i → k), (∀ γ, ∀ m ∈ N, a γ i *ᵥ (τ γ ∘ m) ∈ N) → N = ⊥ ∨ N = ⊤)) →
  ∀ (Y : ∀ i, Matrix (n i) (n i) k) (μ : k), (∀ i ∉ J, Y i = 0) → ActsByScalarModuloSpan (S' : Set (ProductIndexedMatrix k n)) S Y μ →
    (∀ (X : ∀ i, Matrix (n i) (n i) k) (ν : k), (∀ i ∉ J, X i = 0) → ActsByScalarModuloSpan (S' : Set (ProductIndexedMatrix k n)) S X ν → ∑ i, (Y i * X i).trace = 0) → Y = 0
def ReplicaNilpotenceReduction : Prop := ReplicaFirstProperty → ReplicaSecondProperty → ReplicaNilpotenceCriterion
def BlockMatrixSystemReduction : Prop := LinearSystemBaseChange → ReplicaNilpotenceCriterion → RationalFormSumVanishing → BlockMatrixSystemProperty
def SemilinearActionOfBaseChange : Prop := LinearSystemBaseChange → BlockMatrixSystemProperty → SemilinearMatrixActionProperty
def NormalSubgroupLinearSystemReduction : Prop := AugmentationIdealRepresentationProperty → ReplicaNilpotenceCriterion → SemilinearMatrixActionProperty → TranscendentalElementProperty → NormalSubgroupLinearSystemProperty

end PadicSections.G.Kal

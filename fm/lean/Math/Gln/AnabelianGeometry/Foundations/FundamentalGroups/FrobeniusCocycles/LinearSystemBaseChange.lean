import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.AugmentationIdeal

noncomputable section

namespace PadicSections.G.Kal

open Matrix TensorProduct Polynomial Module Kronecker

def GoodB {k Γ : Type} [Field k] {n : Fin 4 → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (x : Γ → ∀ i, Matrix (n i) (n i) k) : Prop :=
  ∃ r : Γ →₀ k, (r.sum fun _ c => c) = 0 ∧ ∀ Y, (r.sum fun γ c => c • gB (x γ) Y) = Y
def NormalSubgroupLinearSystemProperty : Prop := ∀ (k₀ k H : Type) [Field k₀] [IsAlgClosed k₀] [CharZero k₀] [Field k] [Algebra k₀ k] [Group H] (Γ : Subgroup H) [Γ.Normal] (τ : H →* RingAut k)
    (n : Fin 4 → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (J : Finset (Fin 4)) (d : ℕ) (a : H → ∀ i, Matrix (n i) (n i) k),
  (∀ x, (∀ γ, τ γ x = x) ↔ x ∈ Set.range (algebraMap k₀ k)) → (∀ γ ∈ Γ, τ γ = 1) → (∀ i, a 1 i = 1 ∧ ∀ γ δ, a (γ * δ) i = a γ i * (a δ i).map (τ γ)) →
  (∀ i ∈ J, Fintype.card (n i) = d ∧ ∀ N : Submodule k (n i → k), (∀ γ, ∀ m ∈ N, a γ i *ᵥ (τ γ ∘ m) ∈ N) → N = ⊥ ∨ N = ⊤) →
  (∀ i ∉ J, ∀ γ p q, a γ i p q ∈ Set.range (algebraMap k₀ k)) →
  (∃ γ ∈ Γ, (a γ 0).det * (a γ 1).det / ((a γ 2).det * (a γ 3).det) ∉ Set.range (algebraMap k₀ k)) → GoodB fun γ : Γ => a γ
def TranscendentalElementProperty : Prop := ∀ (k₀ Ω : Type) [Field k₀] [IsAlgClosed k₀] [Field Ω] [CharZero Ω] [Algebra k₀ Ω] (x : Ω), x ∉ Set.range (algebraMap k₀ Ω) →
  ∃ la : Ω → Ω, (∀ a b, a ≠ 0 → b ≠ 0 → la (a * b) = la a + la b) ∧ (∀ c, la (algebraMap k₀ Ω c) = 0) ∧ la x = 1

def Fn {k V : Type} [Field k] [AddCommGroup V] [Module k V] (la : k → k) (x y : Module.End k V) : Prop := ∀ z, ∀ v ∈ x.maxGenEigenspace z, y v = la z • v
def ReplicaFirstProperty : Prop := ∀ (k V : Type) [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (la : k → k) (x : Module.End k V), (∀ y y', Fn la x y → Fn la x y' → y = y') ∧ (∀ μ, ∃ q : k[X], q.eval μ = la μ ∧ ∀ (W : Type) [AddCommGroup W] [Module k W]
    (x' : Module.End k W), aeval x' x.charpoly = 0 → Fn la x' (aeval x' q)) ∧ ∀ y, Fn la x y →
  LinearMap.trace k V y = (x.charpoly.roots.map la).sum ∧ LinearMap.trace k V (x * y) = (x.charpoly.roots.map fun z => z * la z).sum
def ReplicaSecondProperty : Prop := ∀ (k V : Type) [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (la : k → k) (x : Module.End k V) (x' y y' : Module.End k V), Commute x x' → Fn la x y → Fn la x' y' → ((∀ a b, la (a + b) = la a + la b) → Fn la (x + x') (y + y') ∧ Fn la (x - x') (y - y')) ∧
  ((∀ a b, a ≠ 0 → b ≠ 0 → la (a * b) = la a + la b) → IsUnit x → IsUnit x' → Fn la (x * x') (y + y') ∧ Fn la (x * Ring.inverse x') (y - y'))
def LinearSystemBaseChange : Prop := ∀ (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (n : Fin 4 → Type) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (S' S : Submodule k (ProductIndexedMatrix k n)) (X : ∀ i, Matrix (n i) (n i) Ω) (μ : Ω),
  ActsByScalarModuloSpan ((fun Y : ProductIndexedMatrix k n => (Y.map (algebraMap k Ω) : ProductIndexedMatrix Ω n)) '' S') ((fun Y : ProductIndexedMatrix k n => (Y.map (algebraMap k Ω) : ProductIndexedMatrix Ω n)) '' S) X μ ↔ ∀ f : Ω →ₗ[k] k, ActsByScalarModuloSpan (S' : Set _) S (fun i => (X i).map f) (f μ)

end PadicSections.G.Kal

import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlgebraLatticeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CharacteristicPolynomialStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplittingStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SchwarzLemmaStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TateDecompositionStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OperatorLogarithmStatement

open Polynomial Filter Topology

namespace AbsoluteGrothendieck.ResiduesAndForms.C.NondegenerateWitnesses

def existsGainData : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ (δ : ℝ) (n c : ℕ) (E : Type) (_ : AddCommGroup E) (ν : E → ℝ) (ψ : AddMonoid.End E),
      0 < δ ∧ 2 ≤ c ∧ 2 ≤ δ * (p : ℝ) ^ (c - 1) ∧
      (∀ x, 0 ≤ ν x) ∧
      (∀ x y, ν (x + y) ≤ max (ν x) (ν y)) ∧
      (∀ x, ν (p • x) ≤ (p : ℝ)⁻¹ * ν x) ∧
      (∀ x, ν (ψ x) ≤ (p : ℝ) ^ (-(δ / (p : ℝ) ^ n)) * ν x) ∧
      ∃ x, ν (ψ x) ≠ 0

def existsLogarithmData : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ (𝕜 : Type) (_ : NontriviallyNormedField 𝕜) (_ : IsUltrametricDist 𝕜)
      (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace 𝕜 E) (_ : IsUltrametricDist E)
      (_ : CompleteSpace E) (φ : E →L[𝕜] E),
      ‖(p : 𝕜)‖ = (p : ℝ)⁻¹ ∧ ‖φ‖ ≤ ((p : ℝ) ^ 2)⁻¹ ∧ φ ≠ 0

def existsProperSubringData : Prop :=
  ∃ (S : Type) (_ : NormedCommRing S) (_ : IsUltrametricDist S) (A : Subring S) (π : S)
      (N : ℕ) (b : ℕ → S),
      0 < ‖π‖ ∧ ‖π‖ ≤ 1 ∧ (∀ i < N, b i ∈ A) ∧
      (∀ i < N, ‖π‖ ^ i * ‖b i‖ ≤ ‖∑ i ∈ Finset.range N, π ^ i * b i‖) ∧
      ‖π‖ < 1 ∧ 2 ≤ N ∧ A ≠ ⊤ ∧ ∀ i < N, b i ≠ 0

def magnusDataWithoutRegularity : Prop :=
  ∃ (R T : Type) (_ : CommRing R) (_ : IsDomain R) (_ : AddCommGroup T) (_ : Module R T)
      (f₁ f₂ : R) (I : Ideal R) (d : T →ₗ[R] R) (m₁ m₂ : T),
      f₁ ≠ 0 ∧ I ≠ ⊤ ∧ (∀ t, d t ∈ I) ∧ d m₁ = f₁ ∧ d m₂ = f₂ ∧ f₁ • m₂ = f₂ • m₁

def magnusDataWithoutNeZero : Prop :=
  ∃ (R T : Type) (_ : CommRing R) (_ : IsDomain R) (_ : AddCommGroup T) (_ : Module R T)
      (f₁ f₂ : R) (I : Ideal R) (d : T →ₗ[R] R) (m₁ m₂ : T),
      RingTheory.Sequence.IsWeaklyRegular T [f₁, f₂] ∧ I ≠ ⊤ ∧ (∀ t, d t ∈ I) ∧
      d m₁ = f₁ ∧ d m₂ = f₂ ∧ f₁ • m₂ = f₂ • m₁

def magnusDataWithoutNeTop : Prop :=
  ∃ (R T : Type) (_ : CommRing R) (_ : IsDomain R) (_ : AddCommGroup T) (_ : Module R T)
      (f₁ f₂ : R) (I : Ideal R) (d : T →ₗ[R] R) (m₁ m₂ : T),
      RingTheory.Sequence.IsWeaklyRegular T [f₁, f₂] ∧ f₁ ≠ 0 ∧ (∀ t, d t ∈ I) ∧
      d m₁ = f₁ ∧ d m₂ = f₂ ∧ f₁ • m₂ = f₂ • m₁

def magnusDataWithoutIdealValues : Prop :=
  ∃ (R T : Type) (_ : CommRing R) (_ : IsDomain R) (_ : AddCommGroup T) (_ : Module R T)
      (f₁ f₂ : R) (I : Ideal R) (d : T →ₗ[R] R) (m₁ m₂ : T),
      RingTheory.Sequence.IsWeaklyRegular T [f₁, f₂] ∧ f₁ ≠ 0 ∧ I ≠ ⊤ ∧
      d m₁ = f₁ ∧ d m₂ = f₂ ∧ f₁ • m₂ = f₂ • m₁

def magnusDataWithoutFirstLift : Prop :=
  ∃ (R T : Type) (_ : CommRing R) (_ : IsDomain R) (_ : AddCommGroup T) (_ : Module R T)
      (f₁ f₂ : R) (I : Ideal R) (d : T →ₗ[R] R) (m₁ m₂ : T),
      RingTheory.Sequence.IsWeaklyRegular T [f₁, f₂] ∧ f₁ ≠ 0 ∧ I ≠ ⊤ ∧ (∀ t, d t ∈ I) ∧
      d m₂ = f₂ ∧ f₁ • m₂ = f₂ • m₁

def magnusDataWithoutCommutation : Prop :=
  ∃ (R T : Type) (_ : CommRing R) (_ : IsDomain R) (_ : AddCommGroup T) (_ : Module R T)
      (f₁ f₂ : R) (I : Ideal R) (d : T →ₗ[R] R) (m₁ m₂ : T),
      RingTheory.Sequence.IsWeaklyRegular T [f₁, f₂] ∧ f₁ ≠ 0 ∧ I ≠ ⊤ ∧ (∀ t, d t ∈ I) ∧
      d m₁ = f₁ ∧ d m₂ = f₂

def magnusStepWithoutSecondLift : Prop :=
  ∀ (R T : Type) [CommRing R] [IsDomain R] [AddCommGroup T] [Module R T] (f₁ f₂ : R) (I : Ideal R) (d : T →ₗ[R] R) (m₁ m₂ : T),
    RingTheory.Sequence.IsWeaklyRegular T [f₁, f₂] → f₁ ≠ 0 → I ≠ ⊤ → (∀ t, d t ∈ I) →
      d m₁ = f₁ → f₁ • m₂ = f₂ • m₁ → False

def existsSwapDescentData : Prop :=
  ∃ (M : Type) (_ : NormedRing M) (_ : NormOneClass M) (_ : IsUltrametricDist M)
      (_ : CompleteSpace M) (γ : M ≃+* M) (Mm : Subring M) (R : M →+ M) (C₂ C₃ β : ℝ) (U : M),
      (∀ x, ‖γ x‖ = ‖x‖) ∧ IsClosed (Mm : Set M) ∧
      (∀ x, R x ∈ Mm) ∧ (∀ x, ‖R x‖ ≤ C₂ * ‖x‖) ∧
      (∀ x, ∃ V, x - R x = V - γ V ∧ ‖V‖ ≤ C₂ * C₃ * ‖x‖) ∧
      1 ≤ C₂ ∧ 1 ≤ C₃ ∧ 0 ≤ β ∧ C₂ ^ 2 * C₃ ^ 2 * β < 1 ∧ ‖U - 1‖ ≤ β ∧
      U ∉ Mm ∧ ∃ x, γ x ≠ x

def existsIsotropyData : Prop :=
  ∃ (k : Type) (_ : Field k) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (N N' : Type) (_ : AddCommGroup N) (_ : Module k N) (_ : AddCommGroup N') (_ : Module k N')
      (_ : FiniteDimensional k N) (_ : FiniteDimensional k N')
      (Nx : X → Submodule k N) (Nx' : X → Submodule k N') (b : N →ₗ[k] N' →ₗ[k] k)
      (K : Submodule k N) (K' : Submodule k N') (x : X),
      DirectSum.IsInternal Nx ∧ DirectSum.IsInternal Nx' ∧
      (∀ n, (∀ n', b n n' = 0) → n = 0) ∧ (∀ n', (∀ n, b n n' = 0) → n' = 0) ∧
      (∀ x y, x ≠ y → ∀ n ∈ Nx x, ∀ n' ∈ Nx' y, b n n' = 0) ∧
      K = (⨆ x, K ⊓ Nx x) ∧ K' = (⨆ x, K' ⊓ Nx' x) ∧
      (∀ n, (∀ n' ∈ K', b n n' = 0) → n ∈ K) ∧
      Module.finrank k (Nx x) = 1 ∧ Module.finrank k (Nx' x) = 1 ∧ K' ⊓ Nx' x = ⊥ ∧
      K ≠ ⊤ ∧ K' ≠ ⊥ ∧ ∃ y, y ≠ x

def existsCocycleDescentData : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : TotallyDisconnectedSpace G)
      (M : Type) (_ : NormedRing M) (_ : NormOneClass M) (_ : IsUltrametricDist M)
      (_ : CompleteSpace M) (_ : MulSemiringAction G M) (C₁ ε : ℝ) (U : G → M),
      (∀ (g : G) (x : M), ‖g • x‖ = ‖x‖) ∧
      (∀ H : Subgroup G, IsOpen (H : Set G) → H.Normal →
        ∃ α : M, α ∈ Subring.center M ∧ (∀ h ∈ H, h • α = α) ∧ ‖α‖ ≤ C₁ ∧
          ∃ Q : Finset G, (∀ g : G, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H) ∧ ∑ q ∈ Q, q • α = 1) ∧
      Continuous U ∧ (∀ σ τ, U (σ * τ) = U σ * σ • U τ) ∧ (∀ σ, ‖U σ - 1‖ ≤ ε) ∧
      0 ≤ ε ∧ C₁ * ε < 1 ∧ (∃ σ, U σ ≠ 1) ∧ ∃ (g : G) (x : M), g • x ≠ x

def existsTwoLatticesData : Prop :=
  ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : IsUltrametricDist F) (_ : CompleteSpace F)
      (ε : NNReal) (δ : F →+ F) (C : Subfield F) (U : (Fin 1 → F) →+ (Fin 1 → F))
      (b₁ b₂ : Module.Basis (Fin 1) F (Fin 1 → F)) (A₁ A₂ : Matrix (Fin 1) (Fin 1) (ultrametricUnitBallSubring F)),
      ε < 1 ∧
      (∀ f g : F, δ (f * g) = δ f * g + f * δ g) ∧
      (∀ f : F, ‖δ f‖ ≤ ε * ‖f‖) ∧
      (∀ c ∈ C, δ c = 0) ∧
      (∀ f : F, f ≠ 0 → ∃ c ∈ C, ‖c‖ = ‖f‖) ∧
      (∀ (f : F) (v : Fin 1 → F), U (f • v) = δ f • v + f • U v) ∧
      (∀ j, U (b₁ j) = ∑ i, (A₁ i j : F) • b₁ i) ∧
      (∀ j, U (b₂ j) = ∑ i, (A₂ i j : F) • b₂ i) ∧
      (∃ i j, 1 < ‖b₁.repr (b₂ j) i‖) ∧ δ ≠ 0 ∧ U ≠ 0 ∧ A₁ ≠ A₂

def existsSchwarzCoverNoSection : Prop :=
  ∀ (i : ℕ),
    ∃ (P : Type) (π : P → (Fin 1 → PadicComplex 2))
      (fib : (Fin 1 → PadicComplex 2) → Finset P) (f : P → PadicComplex 2)
      (c : ℕ → (Fin 1 → ℕ) → PadicComplex 2)
      (a : ℕ → (Fin 1 → PadicComplex 2) → PadicComplex 2),
      abA4Hyp 1 2 π fib f c a ∧ (∀ k ≤ 2, ∀ α : Fin 1 → ℕ, ∑ j, α j < k * (i + 1) → c k α = 0) ∧
      (∀ x, ‖f x‖ ≤ 1) ∧ (∃ x x', π x = π x' ∧ f x ≠ f x') ∧
      ¬ ∃ g : (Fin 1 → ℕ) → PadicComplex 2, Tendsto (fun α => ‖g α‖) cofinite (𝓝 0) ∧
        ∀ y : Fin 1 → PadicComplex 2, ‖y‖ ≤ 1 →
          ∃ x ∈ fib y, HasSum (fun α => g α * ∏ j, y j ^ α j) (f x)

end AbsoluteGrothendieck.ResiduesAndForms.C.NondegenerateWitnesses

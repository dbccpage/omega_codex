import Mathlib

namespace CharactersWithLocalConditions

def DistinctEigenvaluesPermutedCyclically : Prop :=
  ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V] (m t q : ℕ)
    (ζ : k) (x φ : V ≃ₗ[k] V), t.Prime → IsPrimitiveRoot ζ t → orderOf (q : ZMod t) = m → 0 < m →
    Module.finrank k V = m →
    (∀ j : ℕ, Module.End.HasEigenvalue (x : V →ₗ[k] V) (ζ ^ q ^ j)) → φ * x * φ⁻¹ = x ^ q →
    ∀ W : Submodule k V, (∀ w ∈ W, x w ∈ W) → (∀ w ∈ W, φ w ∈ W) → W = ⊥ ∨ W = ⊤

def Clifford : Prop :=
  ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (Γ Δ : Subgroup (V ≃ₗ[k] V)), (Module.finrank k V).Prime →
    (∀ W : Submodule k V, (∀ g ∈ Γ, ∀ w ∈ W, g w ∈ W) → W = ⊥ ∨ W = ⊤) →
    (∀ g ∈ Γ, ∀ d ∈ Δ, g * d * g⁻¹ ∈ Δ) →
    (∀ W : Submodule k V, (∀ d ∈ Δ, ∀ w ∈ W, d w ∈ W) → W = ⊥ ∨ W = ⊤) ∨
    (∀ d ∈ Δ, ∃ c : k, ∀ v, d v = c • v) ∨
    ∃ S : Finset (Submodule k V), S.card = Module.finrank k V ∧
      (∀ l ∈ S, Module.finrank k l = 1) ∧ S.sup id = ⊤ ∧
      (∀ g ∈ Γ, ∀ l ∈ S, l.map (g : V →ₗ[k] V) ∈ S) ∧
      ∀ l ∈ S, ∀ l' ∈ S, ∃ g ∈ Γ, l.map (g : V →ₗ[k] V) = l'

def EqualNormWeightsInOrbit : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (O : Set E) (R : ℝ) (μ : E),
    (∀ x ∈ O, ‖x‖ = R) → μ ∈ convexHull ℝ O → ‖μ‖ = R → μ ∈ O

def OrbitEvenOfNormalTwoSubgroup : Prop :=
  ∀ (W X : Type) [Group W] [Finite W] [MulAction W X] (N : Subgroup W) [N.Normal] (l : X),
    IsPGroup 2 N → (∃ n ∈ N, n • l ≠ l) → Even (Nat.card (MulAction.orbit W l))

def EvenSignChangeMovesVector : Prop :=
  ∀ (k : ℕ) (l : Fin k → ℝ), 2 ≤ k → l ≠ 0 →
    ∃ s : Fin k → ℤˣ, ∏ i, s i = 1 ∧ (fun i => ((s i : ℤ) : ℝ) * l i) ≠ l

def ESixOrbitIndicesNotPrime : Prop :=
  (∀ m : ℕ, m.Prime → ¬ (27 ∣ m ∨ 72 ∣ m ∨ 216 ∣ m ∨ 720 ∣ m)) ∧
    51840 = 27 * (2 ^ 4 * Nat.factorial 5) ∧ 51840 = 72 * Nat.factorial 6 ∧
    51840 = 216 * (Nat.factorial 5 * 2) ∧ 51840 = 720 * (6 * 6 * 2)

def SymmetricOrbitPrimeLength : Prop :=
  ∀ (k m : ℕ) (l : Fin k → ℝ), m.Prime →
    Set.ncard {μ : Fin k → ℝ | ∃ σ : Equiv.Perm (Fin k), μ = l ∘ σ} = m → k = m

def TypeAIsogenyDiagramAutomorphism : Prop :=
  ∀ (n : ℕ) (q : Fin n → ℕ) (d : Equiv.Perm (Fin n)), (∀ a, 0 < q a) →
    (∀ a b, (q b : ℤ) * CartanMatrix.A n b a = q a * CartanMatrix.A n (d b) (d a)) →
    (∀ a b, q a = q b) ∧ ∀ a b, CartanMatrix.A n (d a) (d b) = CartanMatrix.A n a b

def ProjectiveGroupOrderFieldBound : Prop :=
  ∀ (m q t : ℕ) (e : ℤ), 1 ≤ m → 2 ≤ q → (e = 1 ∨ e = -1) → 23 ^ (m ^ 2) < t →
    (t : ℤ) ≤ (q : ℤ) ^ (m * (m - 1) / 2) * ∏ d ∈ Finset.Icc 2 m, ((q : ℤ) ^ d - e ^ d) → 23 < q

def FixedPointGroupSandwich : Prop :=
  ∀ (A : Type) [Group A] (F' : A →* A) (N₀ Γ Γ₀ : Subgroup A) (l : ℕ), l.Prime → Finite Γ →
    ⁅N₀, N₀⁆ = N₀ → ⁅F'.eqLocus (MonoidHom.id A), F'.eqLocus (MonoidHom.id A)⁆ = N₀ →
    Subgroup.centralizer (N₀ : Set A) ≤ Subgroup.center A →
    (∀ d ∈ Subgroup.center A, ∃ z ∈ Subgroup.center A, d = z⁻¹ * F' z) →
    (∀ z ∈ Subgroup.center A, ∃ n : ℕ, n.Coprime l ∧ z ^ n = 1) →
    (∀ g, F' g = g → ∃ n : ℕ, n.Coprime l ∧ g ^ n ∈ N₀) →
    Γ₀ ≤ Γ → (∀ g ∈ Γ, ∀ h ∈ Γ₀, g * h * g⁻¹ ∈ Γ₀) →
    N₀ ≤ Γ₀ ⊔ Subgroup.center A → Γ₀ ≤ F'.eqLocus (MonoidHom.id A) ⊔ Subgroup.center A →
    ⁅Γ, Γ⁆ = N₀ ∧ (N₀.relIndex Γ).Coprime l

def CyclotomicSubgroupIndexBound : Prop :=
  ∀ (Γ X B C : Type) [Group Γ] [Finite Γ] [Group X] [Group B] [Finite B] [CommGroup C]
    (N₀ Γ' H : Subgroup Γ) [Γ'.Normal] (i : X →* B × C) (p : X →* Γ ⧸ Γ') (l : ℕ),
    Function.Injective i → Function.Surjective p → ⁅N₀, N₀⁆ = N₀ →
    IsSimpleGroup (N₀ ⧸ Subgroup.center N₀) → Nat.card B < Nat.card (N₀ ⧸ Subgroup.center N₀) →
    N₀.index.Coprime l → Γ' ≤ H → N₀ ≤ H ∧ (N₀.relIndex H).Coprime l

end CharactersWithLocalConditions

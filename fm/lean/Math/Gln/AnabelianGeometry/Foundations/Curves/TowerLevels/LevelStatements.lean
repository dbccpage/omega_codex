import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section S

variable {K k : Type} [Field K] [Field k] [Algebra K k]

def IsLevelFrobeniusMap (𝒯 : T2 K k) (p l : ℕ) (N : Subgroup 𝒯.Pg) (e : ℕ)
    (ψ : fx k 𝒯.ρ' N →+* fx k 𝒯.ρ N) : Prop :=
  (∀ c : k, ψ (algebraMap k (fx k 𝒯.ρ' N) c) = algebraMap k (fx k 𝒯.ρ N) c ^ p ^ e) ∧
  ∃ ε : ℤˣ, ∀ (n : ℕ) (f : fx k 𝒯.ρ' N) (D : B.HDiv k (fx k 𝒯.ρ' N)) (D₁ : B.HDiv k (fx k 𝒯.ρ N)), f ≠ 0 →
      B.IsDivOf k (fx k 𝒯.ρ' N) f (l ^ n • D) → B.IsDivOf k (fx k 𝒯.ρ N) (ψ f) (l ^ n • D₁) →
      ∀ x : B.Pic k (fx k 𝒯.ρ N), 𝒯.IsKummerRelated l N (QuotientAddGroup.mk D) x →
        (QuotientAddGroup.mk D₁ : B.Pic k (fx k 𝒯.ρ N)) = (ε : ℤ) • (p ^ e • x)

theorem se_iff_nhk_and_exists_isLevelFrobeniusMap (𝒯 : T2 K k) (p l : ℕ) (N : Subgroup 𝒯.Pg) :
    𝒯.HasLevelFieldEmbedding p l N ↔ NHk k (fx k 𝒯.ρ' N) ∧ ∃ (e : ℕ) (ψ : fx k 𝒯.ρ' N →+* fx k 𝒯.ρ N), IsLevelFrobeniusMap 𝒯 p l N e ψ := by
  constructor
  · rintro ⟨h0, e, ψ, ε, h1, h2⟩
    exact ⟨h0, e, ψ, h1, ε, h2⟩
  · rintro ⟨h0, e, ψ, h1, ε, h2⟩
    exact ⟨h0, e, ψ, ε, h1, h2⟩

end S

def FrobeniusRaisesExponent : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (N : Subgroup 𝒯.Pg) (e : ℕ) (ψ : fx k 𝒯.ρ' N →+* fx k 𝒯.ρ N), 𝒯.IsTowerPairLevel N →
    IsLevelFrobeniusMap 𝒯 p l N e ψ → ∀ a : ℕ, ∃ ψ' : fx k 𝒯.ρ' N →+* fx k 𝒯.ρ N,
      IsLevelFrobeniusMap 𝒯 p l N (e + a) ψ' ∧ ∀ y, (ψ' y : 𝒯.T) = (ψ y : 𝒯.T) ^ p ^ a

def LevelMapsAgree : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (N₀ N₁ : Subgroup 𝒯.Pg), N₁ ≤ N₀ → 𝒯.IsTowerPairLevel N₀ → 𝒯.IsTowerPairLevel N₁ → NHk k (fx k 𝒯.ρ' N₀) →
  ∀ (e : ℕ) (ψ₀ : fx k 𝒯.ρ' N₀ →+* fx k 𝒯.ρ N₀) (ψ₁ : fx k 𝒯.ρ' N₁ →+* fx k 𝒯.ρ N₁),
    IsLevelFrobeniusMap 𝒯 p l N₀ e ψ₀ → IsLevelFrobeniusMap 𝒯 p l N₁ e ψ₁ →
    ∀ (y : fx k 𝒯.ρ' N₀) (hy : (y : 𝒯.T') ∈ fx k 𝒯.ρ' N₁), (ψ₀ y : 𝒯.T) = (ψ₁ ⟨y, hy⟩ : 𝒯.T)

def LevelMapRootDescent : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (N₀ N₁ : Subgroup 𝒯.Pg), N₁ ≤ N₀ → 𝒯.IsTowerPairLevel N₀ → 𝒯.IsTowerPairLevel N₁ → N₁.Normal →
  ∀ (e a : ℕ) (ψ₀ : fx k 𝒯.ρ' N₀ →+* fx k 𝒯.ρ N₀) (ψ₁ : fx k 𝒯.ρ' N₁ →+* fx k 𝒯.ρ N₁),
    IsLevelFrobeniusMap 𝒯 p l N₀ e ψ₀ → IsLevelFrobeniusMap 𝒯 p l N₁ (e + a) ψ₁ →
    (∀ (y : fx k 𝒯.ρ' N₀) (hy : (y : 𝒯.T') ∈ fx k 𝒯.ρ' N₁), (ψ₁ ⟨y, hy⟩ : 𝒯.T) = (ψ₀ y : 𝒯.T) ^ p ^ a) →
    ∃ ψ₁' : fx k 𝒯.ρ' N₁ →+* fx k 𝒯.ρ N₁, IsLevelFrobeniusMap 𝒯 p l N₁ e ψ₁'

def NormalLevelEquivariance : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (N : Subgroup 𝒯.Pg), 𝒯.IsTowerPairLevel N → N.Normal → NHk k (fx k 𝒯.ρ' N) →
  ∀ (e : ℕ) (ψ : fx k 𝒯.ρ' N →+* fx k 𝒯.ρ N), IsLevelFrobeniusMap 𝒯 p l N e ψ →
    ∀ (g : 𝒯.Pg) (y : 𝒯.T') (hy : y ∈ fx k 𝒯.ρ' N) (hgy : 𝒯.ρ' g y ∈ fx k 𝒯.ρ' N),
      𝒯.ρ g (ψ ⟨y, hy⟩ : 𝒯.T) = (ψ ⟨𝒯.ρ' g y, hgy⟩ : 𝒯.T)

def UniversalDomainExists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k] [Algebra K k]
    [IsAlgClosure K k], ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (_ : Algebra k Ω) (_ : IsScalarTower K k Ω),
      IsUniversalDomain p K k Ω ∧ IsUniversalDomain p k k Ω

end PadicSections.G.Mv

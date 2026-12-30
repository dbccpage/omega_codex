import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def BaseLevelCharacters : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∃ J₀ : Finset 𝒯.T',
  (∃ χ : Fin 4 → ((Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ),
    (∀ i (g : (Sab 𝒯.d 𝒯.ρ' ∅)), (g : 𝒯.Pg) ∈ Sab 𝒯.d 𝒯.ρ' (J₀ : Set 𝒯.T') → χ i g = 1) ∧
    (∀ i, χ i ≠ 1) ∧ (∀ i j, orderOf (χ i) = orderOf (χ j) → i = j) ∧ ∀ i, 𝒯.IsOrdinaryCharacter p l Ω (χ i)) ∧
  ∃ χ : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ,
    (∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ Sab 𝒯.d 𝒯.ρ' (J₀ : Set 𝒯.T') → χ g = 1) ∧
    ∀ g : ℕ, B.IsGenus k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) g → 2 * g ^ 2 < orderOf χ

def NormalLevelBelowFiniteSet : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ J₀ : Finset 𝒯.T', ∃ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N ∧ N ≤ Sab 𝒯.d 𝒯.ρ' (J₀ : Set 𝒯.T') ∧ N.Normal

end PadicSections.G.Mv

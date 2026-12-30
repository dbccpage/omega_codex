import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IsCompatibleModelAction {K k : Type} [Field K] [Field k] [Algebra K k] {𝒯 : T2 K k} {Ω : Type} [Field Ω]
    [Algebra k Ω] {l : ℕ} [Fact l.Prime] {N : Subgroup 𝒯.Pg} (𝓕 : Fr 𝒯 Ω l N)
    (ρ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)) : Prop :=
  ∀ (g : ↥(Sab 𝒯.d 𝒯.ρ' ∅)) (z z₁ : 𝓕.Z), (z₁ : 𝒯.T) = 𝒯.ρ g z → ρ g (𝓕.Zm.j z) = 𝓕.Zm.j z₁

def CompatibleModelActionExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∃ ρ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F),
      (∀ g : ↥(Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → ρ g = 1) ∧ (∀ g, ρ g ∈ RationalAutomorphisms k 𝓕.Zm.C) ∧ IsCompatibleModelAction 𝓕 ρ

def ModelActionPreservesSpan : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ ρ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F),
      (∀ g : ↥(Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → ρ g = 1) → (∀ g, ρ g ∈ RationalAutomorphisms k 𝓕.Zm.C) → IsCompatibleModelAction 𝓕 ρ →
    ∀ (Δ' : CoordinateDerivation₂ 𝓕.Zm.C) (g : ↥(Sab 𝒯.d 𝒯.ρ' ∅)), ∀ ω ∈ Sl p Δ' 𝓕.T 𝓕.π', Δ'.sh (ρ g) ω ∈ Sl p Δ' 𝓕.T 𝓕.π'

def NontrivialCharacterHasEigenvector : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ ρ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F),
      (∀ g : ↥(Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → ρ g = 1) → (∀ g, ρ g ∈ RationalAutomorphisms k 𝓕.Zm.C) → IsCompatibleModelAction 𝓕 ρ →
    ∀ (Δ' : CoordinateDerivation₂ 𝓕.Zm.C) (χ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ),
      (∀ g : ↥(Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → χ g = 1) → χ ≠ 1 → 𝒯.IsOrdinaryCharacter p l Ω χ →
      ∃ ω ∈ Sl p Δ' 𝓕.T 𝓕.π', ω ≠ 0 ∧ ∀ g, Δ'.sh (ρ g) ω = algebraMap k Ω ((χ g : kˣ) : k) • ω

end PadicSections.G.Mv

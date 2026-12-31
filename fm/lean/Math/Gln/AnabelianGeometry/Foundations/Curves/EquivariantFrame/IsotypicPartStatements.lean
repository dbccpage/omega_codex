import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.StabilityStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def RamanujanPartNonzero : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ (ρY : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F))
      (ρZ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)), IsCompatibleActionPair 𝓕 ρY ρZ →
    ∀ (Δ' : CoordinateDerivation₂ 𝓕.Zm.C) (χ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ),
      (∀ g : ↥(Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → χ g = 1) → χ ≠ 1 → 𝒯.IsOrdinaryCharacter p l Ω χ →
    ∀ (Q : Type) [Group Q] [Fintype Q] (q : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* Q), Function.Surjective q →
      (∀ g, q g = 1 ↔ (g : 𝒯.Pg) ∈ N) →
    ∀ (ρQ : Q →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)), (∀ g, ρQ (q g) = ρZ g) →
    ∀ (χQ : Q →* Ωˣ), (∀ g, ((χQ (q g) : Ωˣ) : Ω) = algebraMap k Ω ((χ g : kˣ) : k)) →
    ∀ s : ℕ, 1 ≤ s → orderOf χQ = l ^ s →
      ∃ ω ∈ Sl p Δ' 𝓕.T 𝓕.π', ω ≠ 0 ∧
        ∑ x : Q, ((rm l s χQ x : ℤ) : Ω) • Δ'.sh (ρQ x) ω = (Fintype.card Q : Ω) • ω

def FixedVectorYieldsEigenvector : Prop :=
  ∀ (Ω : Type) [Field Ω] (V : Type) [AddCommGroup V] [Module Ω V] (Q : Type) [Group Q] [Fintype Q]
    (A : Q → V →ₗ[Ω] V), (∀ v, A 1 v = v) → (∀ x y v, A (x * y) v = A x (A y v)) →
  ∀ (l : ℕ) [Fact l.Prime] (s : ℕ) (χ : Q →* Ωˣ), ((Fintype.card Q : ℕ) : Ω) ≠ 0 → 1 ≤ s →
    orderOf χ = l ^ s →
  ∀ S : Submodule Ω V, (∀ x, ∀ v ∈ S, A x v ∈ S) →
  ∀ ω ∈ S, ω ≠ 0 → ∑ x : Q, ((rm l s χ x : ℤ) : Ω) • A x ω = (Fintype.card Q : Ω) • ω →
    ∃ b : ℕ, ¬ l ∣ b ∧ ∃ w ∈ S, w ≠ 0 ∧ ∀ x, A x w = ((χ x : Ωˣ) : Ω) ^ b • w

end PadicSections.G.Mv

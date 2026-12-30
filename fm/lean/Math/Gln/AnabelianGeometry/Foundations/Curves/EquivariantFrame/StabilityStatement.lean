import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.ActionPairDefs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def ActionPairPreservesSpan : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ (ρY : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F))
      (ρZ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)), IsCompatibleActionPair 𝓕 ρY ρZ →
    ∀ (Δ' : CoordinateDerivation₂ 𝓕.Zm.C) (g : ↥(Sab 𝒯.d 𝒯.ρ' ∅)), ∀ ω ∈ Sl p Δ' 𝓕.T 𝓕.π', Δ'.sh (ρZ g) ω ∈ Sl p Δ' 𝓕.T 𝓕.π'

end PadicSections.G.Mv

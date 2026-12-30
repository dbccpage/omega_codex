import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.EquivariantFrame.ModelActionStatements

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IsCompatibleActionPair {K k : Type} [Field K] [Field k] [Algebra K k] {𝒯 : T2 K k} {Ω : Type} [Field Ω]
    [Algebra k Ω] {l : ℕ} [Fact l.Prime] {N : Subgroup 𝒯.Pg} (𝓕 : Fr 𝒯 Ω l N)
    (ρY : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F))
      (ρZ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)) : Prop :=
  (∀ g : ↥(Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → ρY g = 1) ∧
  (∀ g : ↥(Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → ρZ g = 1) ∧
  (∀ g, ρY g ∈ RationalAutomorphisms k 𝓕.M.C) ∧ (∀ g, ρZ g ∈ RationalAutomorphisms k 𝓕.Zm.C) ∧
  (∀ (g : ↥(Sab 𝒯.d 𝒯.ρ' ∅)) (x x₁ : fx k 𝒯.ρ' N), (x₁ : 𝒯.T') = 𝒯.ρ' g x → ρY g (𝓕.M.j x) = 𝓕.M.j x₁) ∧
  IsCompatibleModelAction 𝓕 ρZ ∧
  ∀ (g : ↥(Sab 𝒯.d 𝒯.ρ' ∅)) (t : Fin (𝓕.r + 1)) (V V' : 𝓕.Zm.C.CurvePlace₂) (X X₁ : 𝓕.T₀.M),
      𝓕.pr t (𝓕.π' V - 𝓕.π' V') = ZarhinThetaJacobians.cl 𝓕.T₀ X →
      (𝓕.i X₁ : 𝓕.M.C.Dv) = B.HDiv.push (ka (ρY g)) (𝓕.i X : 𝓕.M.C.Dv) →
      𝓕.pr t (𝓕.π' (B.HPlace.push (ka (ρZ g)) V) - 𝓕.π' (B.HPlace.push (ka (ρZ g)) V')) = ZarhinThetaJacobians.cl 𝓕.T₀ X₁

def CompatibleActionPairExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∃ (ρY : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F))
      (ρZ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)), IsCompatibleActionPair 𝓕 ρY ρZ

def CharacterPowerHasEigenform : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p →
    ∀ (ρY : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.M.C.F ≃ₐ[Ω] 𝓕.M.C.F))
      (ρZ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* (𝓕.Zm.C.F ≃ₐ[Ω] 𝓕.Zm.C.F)), IsCompatibleActionPair 𝓕 ρY ρZ →
    ∀ (Δ' : CoordinateDerivation₂ 𝓕.Zm.C) (χ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ),
      (∀ g : ↥(Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → χ g = 1) → χ ≠ 1 → 𝒯.IsOrdinaryCharacter p l Ω χ →
      ∃ a : ℕ, ¬ l ∣ a ∧ ∃ ω ∈ Sl p Δ' 𝓕.T 𝓕.π', ω ≠ 0 ∧
        ∀ g, Δ'.sh (ρZ g) ω = algebraMap k Ω ((χ g : kˣ) : k) ^ a • ω

end PadicSections.G.Mv

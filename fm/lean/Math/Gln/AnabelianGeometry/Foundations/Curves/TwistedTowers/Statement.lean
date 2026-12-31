import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.TwistHalves

open PadicSections.G.Mv PadicSections.G.ThetaVarieties

def TowerTwistHalfStatement : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ [CharP k p], (𝒯.twL p).IsValidTowerPair l ∧
    ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
    ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N →
      ((𝒯.twL p).IsAdmissibleNormalLevel p l Ω N ↔ 𝒯.IsAdmissibleNormalLevel p l Ω N) ∧ ((𝒯.twL p).HasLevelFieldEmbedding p l N → 𝒯.HasLevelFieldEmbedding p l N)

def TwistRightStatement : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ [CharP k p], (𝒯.twR p).IsValidTowerPair l ∧
    ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
    ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N →
      ((𝒯.twR p).IsAdmissibleNormalLevel p l Ω N ↔ 𝒯.IsAdmissibleNormalLevel p l Ω N) ∧ ((𝒯.twR p).HasLevelFieldEmbedding p l N → 𝒯.HasLevelFieldEmbedding p l N)

theorem twistedTowers_of_left_of_right (hL : TowerTwistHalfStatement) (hR : TwistRightStatement) : TwT := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 _
  obtain ⟨hL1, hL2⟩ := hL p l K k hl hK 𝒯 h𝒯
  obtain ⟨hR1, hR2⟩ := hR p l K k hl hK 𝒯 h𝒯
  refine ⟨hL1, hR1, fun Ω _ _ _ _ h1 h2 N hN => ?_⟩
  obtain ⟨a1, a2⟩ := hL2 Ω h1 h2 N hN
  obtain ⟨b1, b2⟩ := hR2 Ω h1 h2 N hN
  exact ⟨a1, b1, a2, b2⟩

end PadicSections.G.TwistHalves

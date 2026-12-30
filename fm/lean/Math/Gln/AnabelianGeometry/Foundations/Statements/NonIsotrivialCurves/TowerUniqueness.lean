import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B

def TwoTowersUniqueness : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l → ∀ (e : ℕ) (ψ ψ' : 𝒯.T' →+* 𝒯.T),
    (∀ c : k, ψ (algebraMap k 𝒯.T' c) = algebraMap k 𝒯.T c ^ p ^ e) →
    (∀ c : k, ψ' (algebraMap k 𝒯.T' c) = algebraMap k 𝒯.T c ^ p ^ e) →
    (∀ g ∈ 𝒯.d.ker, ∀ y : 𝒯.T', 𝒯.ρ g (ψ y) = ψ (𝒯.ρ' g y)) →
    (∀ g ∈ 𝒯.d.ker, ∀ y : 𝒯.T', 𝒯.ρ g (ψ' y) = ψ' (𝒯.ρ' g y)) → ψ = ψ'

end PadicSections.G.Mv

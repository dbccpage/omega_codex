import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def RamanujanCombinationNonzeroOnPrimary : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → 𝒯.IsAdmissibleNormalLevel p l Ω N →
  ∀ χ : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ, (∀ g : ↥(Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → χ g = 1) → χ ≠ 1 →
  ∀ (Q : Type) [Group Q] [Fintype Q] (q : ↥(Sab 𝒯.d 𝒯.ρ' ∅) →* Q) (χQ : Q →* Ωˣ) (s : ℕ),
    Function.Surjective q → (∀ g, q g = 1 ↔ (g : 𝒯.Pg) ∈ N) →
    (∀ g, ((χQ (q g) : Ωˣ) : Ω) = algebraMap k Ω ((χ g : kˣ) : k)) → 1 ≤ s → orderOf χQ = l ^ s →
  ∀ s' : Q → B.ConstantPreservingAut₃ k (fx k 𝒯.ρ' N), (∀ g : ↥(Sab 𝒯.d 𝒯.ρ' ∅), IsRestrictedAction 𝒯.ρ' (g : 𝒯.Pg) (fx k 𝒯.ρ' N) (s' (q g))) →
  ∀ n : ℕ, n ≠ 0 → ∃ y' ∈ AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l,
    n • ∑ x : Q, rm l s χQ x • B.Pic.push (s' x) y' ≠ 0

end PadicSections.G.Mv

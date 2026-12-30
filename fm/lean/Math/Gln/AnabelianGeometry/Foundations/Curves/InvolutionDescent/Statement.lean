import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical

namespace PadicSections.G.Mv

def GenusBoundOfPicardInjection : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k : Type) [Field k] [CharP k p], IsAlgClosed k → l ≠ p →
  ∀ (F' Z : Type) [Field F'] [Field Z] [Algebra k F'] [Algebra k Z], B.IsFunField k F' → B.IsFunField k Z →
  ∀ (Q : Type) [AddCommGroup Q] (φ : AddCommGroup.primaryComponent (B.Pic k F') l →+ Q) (u : B.Pic k Z →+ Q),
    Function.Injective φ →
    (∀ x, ∃ z ∈ AddCommGroup.primaryComponent (B.Pic k Z) l, u z = φ x) →
    ∀ g' g : ℕ, B.IsGenus k F' g' → B.IsGenus k Z g → g' ≤ g

def NIc : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → N.Normal →
  ∀ χ : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ, (∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → χ g = 1) →
    (∃ s : ℕ, orderOf χ = l ^ s) →
    (∀ g : ℕ, B.IsGenus k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) g → 2 * g ^ 2 < orderOf χ) →
  ∀ (Z : IntermediateField k 𝒯.T) (hZ : Z ≤ fx k 𝒯.ρ N), B.IsFunField k Z →
    (∀ g ∈ 𝒯.d.ker, ∀ z : Z, ∃ z₁ : Z, (z₁ : 𝒯.T) = 𝒯.ρ g z) →
    (∀ g ∈ 𝒯.d.ker, (∀ z : Z, 𝒯.ρ g z = z) → g ∈ N) →
  ∀ ω : Z ≃ₐ[k] Z,
    (∀ g ∈ 𝒯.d.ker, ∀ z z₁ : Z, (z₁ : 𝒯.T) = 𝒯.ρ g z → ((ω z₁ : Z) : 𝒯.T) = 𝒯.ρ g (ω z : Z)) →
  ∀ n : ℤ, n ≠ 0 →
    ¬ ∀ (x' : B.Pic k (fx k 𝒯.ρ' N)) (x : B.Pic k (fx k 𝒯.ρ N)), 𝒯.IsKummerRelated l N x' x →
      ∃ z ∈ AddCommGroup.primaryComponent (B.Pic k Z) l,
        pu (IntermediateField.inclusion hZ) z = n • x ∧ B.Pic.push (kaA ω) z = -z

end PadicSections.G.Mv

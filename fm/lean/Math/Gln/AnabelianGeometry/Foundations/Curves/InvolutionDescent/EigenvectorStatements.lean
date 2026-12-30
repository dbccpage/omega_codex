import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.DescentStatements

noncomputable section

open Classical

namespace PadicSections.G.Mv

def SubfieldEigenvectorExists : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → N.Normal →
  ∀ χ : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ, (∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → χ g = 1) →
  ∀ (Z : IntermediateField k 𝒯.T), Z ≤ fx k 𝒯.ρ N →
    (∀ g ∈ 𝒯.d.ker, ∀ z : Z, ∃ z₁ : Z, (z₁ : 𝒯.T) = 𝒯.ρ g z) →
    (∀ g ∈ 𝒯.d.ker, (∀ z : Z, 𝒯.ρ g z = z) → g ∈ N) →
    ∃ y : Z, y ≠ 0 ∧ ∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), 𝒯.ρ g (y : 𝒯.T) = algebraMap k 𝒯.T (χ g) * y

def EigenvectorKummerDivisor : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → N.Normal →
  ∀ χ : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ, (∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → χ g = 1) →
  ∀ s : ℕ, orderOf χ = l ^ s → ∀ y : fx k 𝒯.ρ N, y ≠ 0 →
    (∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), 𝒯.ρ g (y : 𝒯.T) = algebraMap k 𝒯.T (χ g) * y) →
    ∃ (f : fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) (D : B.HDiv k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅))),
      (f : 𝒯.T) = (y : 𝒯.T) ^ (l ^ s) ∧ B.IsDivOf k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) f (l ^ s • D) ∧
      ∀ m : ℕ, m • (QuotientAddGroup.mk D : B.Pic k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅))) = 0 → l ^ s ∣ m

def KummerClassAntiInvariantDescent : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → N.Normal →
  ∀ χ : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ, (∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → χ g = 1) →
    ∀ s : ℕ, orderOf χ = l ^ s →
    (∀ g : ℕ, B.IsGenus k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) g → 2 * g ^ 2 < orderOf χ) →
  ∀ (Z : IntermediateField k 𝒯.T) (hZ : Z ≤ fx k 𝒯.ρ N), B.IsFunField k Z →
    (∀ g ∈ 𝒯.d.ker, ∀ z : Z, ∃ z₁ : Z, (z₁ : 𝒯.T) = 𝒯.ρ g z) →
    (∀ g ∈ 𝒯.d.ker, (∀ z : Z, 𝒯.ρ g z = z) → g ∈ N) →
  ∀ ω : Z ≃ₐ[k] Z,
    (∀ g ∈ 𝒯.d.ker, ∀ z z₁ : Z, (z₁ : 𝒯.T) = 𝒯.ρ g z → ((ω z₁ : Z) : 𝒯.T) = 𝒯.ρ g (ω z : Z)) →
  ∀ n : ℤ, n ≠ 0 →
    (∀ (x' : B.Pic k (fx k 𝒯.ρ' N)) (x : B.Pic k (fx k 𝒯.ρ N)), 𝒯.IsKummerRelated l N x' x →
      ∃ z ∈ AddCommGroup.primaryComponent (B.Pic k Z) l,
        pu (IntermediateField.inclusion hZ) z = n • x ∧ B.Pic.push (kaA ω) z = -z) →
  ∀ ω₂ : ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) ≃ₐ[k] ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)),
    (∀ z : ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)), ((ω₂ z : ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅))) : 𝒯.T) = ((ω ⟨z, (inf_le_left : Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅) ≤ Z) z.2⟩ : Z) : 𝒯.T)) →
  ∀ χ' : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ, (∃ N₁ : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N₁ ∧ ∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N₁ → χ' g = 1) →
  ∀ (y : 𝒯.T) (m : ℕ) (f : fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) (D : B.HDiv k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅))),
    (∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), 𝒯.ρ g y = algebraMap k 𝒯.T (χ' g) * y) → y ^ (l ^ m) = (f : 𝒯.T) → f ≠ 0 →
    B.IsDivOf k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) f (l ^ m • D) →
    ∃ e ∈ AddCommGroup.primaryComponent (B.Pic k ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅))) l, B.Pic.push (kaA ω₂) e = -e ∧
      pu (IntermediateField.inclusion (inf_le_right : Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅) ≤ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅))) e = QuotientAddGroup.mk D

def SeparableDegreeSqBound : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ N : Subgroup 𝒯.Pg, 𝒯.IsTowerPairLevel N → N.Normal →
  ∀ χ : (Sab 𝒯.d 𝒯.ρ' ∅) →* kˣ, (∀ g : (Sab 𝒯.d 𝒯.ρ' ∅), (g : 𝒯.Pg) ∈ N → χ g = 1) →
    ∀ s : ℕ, orderOf χ = l ^ s →
    (∀ g : ℕ, B.IsGenus k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) g → 2 * g ^ 2 < orderOf χ) →
  ∀ (Z : IntermediateField k 𝒯.T) (hZ : Z ≤ fx k 𝒯.ρ N), B.IsFunField k Z →
    (∀ g ∈ 𝒯.d.ker, ∀ z : Z, ∃ z₁ : Z, (z₁ : 𝒯.T) = 𝒯.ρ g z) →
    (∀ g ∈ 𝒯.d.ker, (∀ z : Z, 𝒯.ρ g z = z) → g ∈ N) →
  ∀ ω : Z ≃ₐ[k] Z,
    (∀ g ∈ 𝒯.d.ker, ∀ z z₁ : Z, (z₁ : 𝒯.T) = 𝒯.ρ g z → ((ω z₁ : Z) : 𝒯.T) = 𝒯.ρ g (ω z : Z)) →
  ∀ n : ℤ, n ≠ 0 →
    (∀ (x' : B.Pic k (fx k 𝒯.ρ' N)) (x : B.Pic k (fx k 𝒯.ρ N)), 𝒯.IsKummerRelated l N x' x →
      ∃ z ∈ AddCommGroup.primaryComponent (B.Pic k Z) l,
        pu (IntermediateField.inclusion hZ) z = n • x ∧ B.Pic.push (kaA ω) z = -z) →
  2 * (@Field.finSepDegree ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) _ _
      (IntermediateField.inclusion (inf_le_right : Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅) ≤ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅))).toRingHom.toAlgebra) ^ 2 < l ^ s

end PadicSections.G.Mv

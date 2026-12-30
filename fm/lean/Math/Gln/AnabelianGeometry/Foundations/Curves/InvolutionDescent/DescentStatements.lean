import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

def NIa : Prop :=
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
  ∃ (Z₂ : IntermediateField k 𝒯.T) (h2 : Z₂ ≤ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) (ω₂ : Z₂ ≃ₐ[k] Z₂) (f u : Z₂)
    (D : B.HDiv k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅))) (e : B.Pic k Z₂),
    B.IsFunField k Z₂ ∧
    2 * (@Field.finSepDegree Z₂ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) _ _
      (IntermediateField.inclusion h2).toRingHom.toAlgebra) ^ 2 < l ^ s ∧
    f ≠ 0 ∧ u ≠ 0 ∧ ω₂ f = u ^ (l ^ s) * f ∧
    B.IsDivOf k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) (IntermediateField.inclusion h2 f) (l ^ s • D) ∧
    (∀ m : ℕ, m • (QuotientAddGroup.mk D : B.Pic k (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅))) = 0 → l ^ s ∣ m) ∧
    e ∈ AddCommGroup.primaryComponent (B.Pic k Z₂) l ∧ B.Pic.push (kaA ω₂) e = -e ∧
    pu (IntermediateField.inclusion h2) e = QuotientAddGroup.mk D

def NIb : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (k : Type) [Field k] [CharP k p], IsAlgClosed k → l ≠ p →
  ∀ (Z F : Type) [Field Z] [Field F] [Algebra k Z] [Algebra k F], B.IsFunField k Z → B.IsFunField k F →
  ∀ (a : Z →ₐ[k] F) (b s : ℕ), b ≤ s →
    @Field.finSepDegree Z F _ _ a.toRingHom.toAlgebra < l ^ (b + 1) →
    ¬ l ^ (b + 1) ∣ @Module.finrank Z F _ _ a.toRingHom.toAlgebra.toModule ∧
    ∀ (f : Z) (D : B.HDiv k F), f ≠ 0 → B.IsDivOf k F (a f) (l ^ s • D) →
      ∃ E : B.HDiv k Z, B.IsDivOf k Z f (l ^ (s - b) • E) ∧ ZarhinThetaJacobians.IsDivisorPullback₂ a E (l ^ b • D)

end PadicSections.G.Mv

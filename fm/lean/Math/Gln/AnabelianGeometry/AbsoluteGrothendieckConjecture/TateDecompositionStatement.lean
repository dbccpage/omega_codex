import Mathlib

open Filter Topology

namespace AbsoluteGrothendieck

def tateIndex (p : ℕ) : Type := Σ j : ℕ, {k : ℕ // k < p ^ j ∧ (0 < j → ¬ p ∣ k)}

def tateIndexZero (p : ℕ) : tateIndex p :=
  ⟨0, 0, by simp, fun h => absurd h (lt_irrefl 0)⟩

def tateIndexUnit {S : Type} [Monoid S] (p m : ℕ) (ζ : ℕ → Sˣ) (t : tateIndex p) : S :=
  ((ζ (m + t.1) : S)) ^ (t.2.1 : ℕ)

def hasZeroTateComponent (p m : ℕ) {S : Type} [NormedCommRing S] (A : Subring S) (ζ : ℕ → Sˣ)
    (x : S) : Prop :=
  ∃ a : tateIndex p → S, (∀ t, a t ∈ A) ∧
    HasSum (fun t => tateIndexUnit p m ζ t * a t) x ∧ a (tateIndexZero p) = 0

def basisChangeOneAddPiPow : Prop :=
  ∀ (S : Type) [NormedCommRing S] [IsUltrametricDist S] (A : Subring S) (π : S) (N : ℕ)
    (b : ℕ → S),
    0 < ‖π‖ → ‖π‖ ≤ 1 → (∀ i < N, b i ∈ A) →
    (∀ i < N, ‖π‖ ^ i * ‖b i‖ ≤ ‖∑ i ∈ Finset.range N, π ^ i * b i‖) →
    ∃ b' : ℕ → S, (∀ l < N, b' l ∈ A) ∧
      ∑ i ∈ Finset.range N, π ^ i * b i = ∑ l ∈ Finset.range N, (1 + π) ^ l * b' l ∧
      ∀ l < N, ‖b' l‖ ≤ (‖π‖ ^ (N - 1))⁻¹ * ‖∑ i ∈ Finset.range N, π ^ i * b i‖

def tateDecompositionHyp (p m : ℕ) (u : ℤ) (S : Type) [NormedCommRing S] (A : Subring S)
    (ζ : ℕ → Sˣ) (γ : S ≃+* S) (r ρ C₂ : ℝ) : Prop :=
  2 ≤ m ∧ ¬ (p : ℤ) ∣ u ∧
  (∀ n, ζ (n + 1) ^ p = ζ n) ∧
  (∀ n, ‖(ζ n : S)‖ ≤ 1 ∧ ‖(((ζ n)⁻¹ : Sˣ) : S)‖ ≤ 1) ∧
  (ζ m : S) ∈ A ∧ (((ζ m)⁻¹ : Sˣ) : S) ∈ A ∧
  IsClosed (A : Set S) ∧
  (∀ x : S, ∃ a : tateIndex p → S, (∀ t, a t ∈ A) ∧
      HasSum (fun t => tateIndexUnit p m ζ t * a t) x ∧ ∀ t, ‖a t‖ ≤ C₂ * ‖x‖) ∧
  (∀ a : tateIndex p → S, (∀ t, a t ∈ A) →
      HasSum (fun t => tateIndexUnit p m ζ t * a t) 0 → ∀ t, a t = 0) ∧
  (∀ x, ‖γ x‖ = ‖x‖) ∧ (∀ a ∈ A, γ a ∈ A) ∧
  (∀ n, γ (ζ n : S) = ((ζ n ^ (1 + (p : ℤ) ^ m * u) : Sˣ) : S)) ∧
  0 < r ∧ 0 ≤ ρ ∧ ρ < r ∧
  (∀ v : ℤ, ¬ (p : ℤ) ∣ v →
      ∃ y ∈ A, (((ζ 1 ^ v : Sˣ) : S) - 1) * y = 1 ∧ ‖y‖ ≤ r⁻¹) ∧
  (∀ j : ℕ, ∀ a ∈ A, ‖(⇑γ)^[p ^ j] a - a‖ ≤ ρ * ‖a‖)

def tateGammaSubOneInvertible : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (u : ℤ) (S : Type) [NormedCommRing S]
    [IsUltrametricDist S] [CompleteSpace S] (A : Subring S) (ζ : ℕ → Sˣ) (γ : S ≃+* S)
    (r ρ C₂ : ℝ),
    tateDecompositionHyp p m u S A ζ γ r ρ C₂ →
    (∀ x, hasZeroTateComponent p m A ζ x → hasZeroTateComponent p m A ζ (γ x)) ∧
    (∀ y, hasZeroTateComponent p m A ζ y →
      ∃ x, hasZeroTateComponent p m A ζ x ∧ γ x - x = y ∧ ‖x‖ ≤ C₂ ^ 2 * r⁻¹ * ‖y‖) ∧
    (∀ x, hasZeroTateComponent p m A ζ x → γ x = x → x = 0)

def tateDecompositionSatisfiable : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (m : ℕ) (u : ℤ) (S : Type) (_ : NormedCommRing S)
    (_ : IsUltrametricDist S) (_ : CompleteSpace S) (A : Subring S) (ζ : ℕ → Sˣ)
    (γ : S ≃+* S) (r ρ C₂ : ℝ),
    tateDecompositionHyp p m u S A ζ γ r ρ C₂ ∧ ∃ y, hasZeroTateComponent p m A ζ y ∧ y ≠ 0

def cocycleNearOneCoboundary : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G]
    (M : Type) [NormedRing M] [NormOneClass M] [IsUltrametricDist M] [CompleteSpace M]
    [MulSemiringAction G M] (C₁ ε : ℝ) (U : G → M),
    (∀ (g : G) (x : M), ‖g • x‖ = ‖x‖) →
    (∀ H : Subgroup G, IsOpen (H : Set G) → H.Normal →
      ∃ α : M, α ∈ Subring.center M ∧ (∀ h ∈ H, h • α = α) ∧ ‖α‖ ≤ C₁ ∧
        ∃ Q : Finset G, (∀ g : G, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H) ∧ ∑ q ∈ Q, q • α = 1) →
    Continuous U →
    (∀ σ τ, U (σ * τ) = U σ * σ • U τ) →
    (∀ σ, ‖U σ - 1‖ ≤ ε) →
    0 ≤ ε → C₁ * ε < 1 →
    ∃ B : Mˣ, ‖(B : M) - 1‖ ≤ C₁ * ε ∧ ∀ σ, U σ = (B : M) * σ • ((B⁻¹ : Mˣ) : M)

def unitNearOneDescent : Prop :=
  ∀ (M : Type) [NormedRing M] [NormOneClass M] [IsUltrametricDist M] [CompleteSpace M]
    (γ : M ≃+* M) (Mm : Subring M) (R : M →+ M) (C₂ C₃ β : ℝ) (U : M),
    (∀ x, ‖γ x‖ = ‖x‖) → IsClosed (Mm : Set M) →
    (∀ x, R x ∈ Mm) → (∀ x, ‖R x‖ ≤ C₂ * ‖x‖) →
    (∀ x, ∃ V, x - R x = V - γ V ∧ ‖V‖ ≤ C₂ * C₃ * ‖x‖) →
    1 ≤ C₂ → 1 ≤ C₃ → 0 ≤ β → C₂ ^ 2 * C₃ ^ 2 * β < 1 → ‖U - 1‖ ≤ β →
    ∃ X : M, ‖X‖ ≤ C₂ * C₃ * β ∧ IsUnit (1 + X) ∧
      ∃ Y ∈ Mm, (1 + X) * Y = U * γ (1 + X) ∧ ‖Y - 1‖ ≤ C₂ * β

def tateDecompositionAndDescent : Prop :=
  basisChangeOneAddPiPow ∧ tateGammaSubOneInvertible ∧ tateDecompositionSatisfiable ∧ cocycleNearOneCoboundary ∧ unitNearOneDescent

end AbsoluteGrothendieck

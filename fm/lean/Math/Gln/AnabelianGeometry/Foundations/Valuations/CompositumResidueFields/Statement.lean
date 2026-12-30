import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

def ResidueFiniteOfBoundedRoot : Prop :=
  ∀ (M : Type) [Field M] (p : ℕ), p.Prime → ∀ [CharP M p] (v : ValuationSubring M) (K0 : Subfield M)
    (d D : ℕ), 1 ≤ d →
    (∀ x ∈ K0, x ∈ v → v.valuation (x ^ (p ^ d) - x) < 1) →
    (∀ u : M, ∃ f : Polynomial M, f ≠ 0 ∧ f.natDegree ≤ D ∧ (∀ i, f.coeff i ∈ K0) ∧ f.eval u = 0) →
    ∀ u ∈ v, ∃ j : ℕ, 1 ≤ j ∧ j ≤ D ∧ v.valuation (u ^ (p ^ (d * j)) - u) < 1

def LiftToConjugateIntersection : Prop :=
  ∀ (M G : Type) [Field M] [Group G] [Finite G] [MulSemiringAction G M] (p : ℕ), p.Prime →
    ∀ [CharP M p] (v : ValuationSubring M) (m : ℕ), 1 ≤ m →
    (∀ x ∈ v, v.valuation (x ^ (p ^ m) - x) < 1) →
    ∀ u ∈ v, ∃ b : M, (∀ g : G, g • b ∈ v) ∧ v.valuation (u - b) < 1

def FrobeniusIdModMaxOnConjugateInter : Prop :=
  ∀ (M G : Type) [Field M] [Group G] [Finite G] [MulSemiringAction G M] (p : ℕ), p.Prime →
    ∀ [CharP M p] (v : ValuationSubring M) (e N m : ℕ), 1 ≤ e → 1 ≤ N → e ∣ m → 1 ≤ m →
    (∀ x ∈ v, (∀ g : G, g • x = x) → v.valuation (x ^ (p ^ e) - x) < 1) →
    (∀ g : G, (∀ c : M, c ^ (p ^ (e * N)) = c → g • c = c) → ∀ x : M, g • x = x) →
    (∀ x ∈ v, v.valuation (x ^ (p ^ m) - x) < 1) →
    ∀ x : M, (∀ g : G, g • x ∈ v) → v.valuation (x ^ (p ^ (e * N)) - x) < 1

def ResidueFieldPowFixed : Prop :=
  ∀ (M G : Type) [Field M] [Group G] [Finite G] [MulSemiringAction G M] (p : ℕ), p.Prime →
    ∀ [CharP M p] (v : ValuationSubring M) (e N : ℕ), 1 ≤ e → 1 ≤ N →
    (∀ x ∈ v, (∀ g : G, g • x = x) → v.valuation (x ^ (p ^ e) - x) < 1) →
    (∀ g : G, (∀ c : M, c ^ (p ^ (e * N)) = c → g • c = c) → ∀ x : M, g • x = x) →
    ∀ u ∈ v, v.valuation (u ^ (p ^ (e * N)) - u) < 1

end KummerReductionSourceData
end G
end PadicSections

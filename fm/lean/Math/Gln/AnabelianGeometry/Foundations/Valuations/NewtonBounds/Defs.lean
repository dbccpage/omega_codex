import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace NewtonIdentityPowerSums

open Finset

variable {K : Type} [Field K] (v : AddValuation K (WithTop ℚ))

def es {r : ℕ} (a : Fin r → K) (k : ℕ) : K := (Finset.univ.val.map a).esymm k

def ps {r : ℕ} (a : Fin r → K) (i : ℕ) : K := ∑ j, a j ^ i

def NewtonLeaf : Prop :=
  ∀ (r s N : ℕ) (a : Fin r → K) (b : Fin s → K) (κ : ℚ),
    (∀ i, 0 ≤ v (a i)) → (∀ i, 0 ≤ v (b i)) →
    (∀ i, 1 ≤ i → i ≤ N → ((κ : ℚ) : WithTop ℚ) ≤ v (ps a i - ps b i)) →
    ∀ k, k ≤ N → ((κ : ℚ) : WithTop ℚ) ≤ v ((k.factorial : K) * (es a k - es b k))

def TargetLeaf : Prop :=
  ∀ (a : Fin 2 → K) (μ : K) (m κ : ℚ),
    (∀ i, 0 ≤ v (a i)) → v μ = (m : WithTop ℚ) →
    (∀ i, 1 ≤ i → i ≤ 2 → ((κ : ℚ) : WithTop ℚ) ≤ v (ps a i - μ ^ i)) →
    v (2 : K) + ((2 * m : ℚ) : WithTop ℚ) < ((κ : ℚ) : WithTop ℚ) →
    ∃ j, v (a j) = (m : WithTop ℚ)

def FinalLeaf : Prop :=
  ∀ (r s r' : ℕ) (a : Fin r → K) (b : Fin s → K) (C m κ : ℚ),
    r ≤ r' → s ≤ r' → 0 ≤ m → C < m →
    (∃ j, v (a j) = (m : WithTop ℚ)) → (∀ i, v (b i) ≤ (C : WithTop ℚ)) →
    (∀ k, k ≤ r' → ((κ : ℚ) : WithTop ℚ) ≤ v ((k.factorial : K) * (es a k - es b k))) →
    v (r'.factorial : K) + (((r' : ℚ) * m : ℚ) : WithTop ℚ) < ((κ : ℚ) : WithTop ℚ) → False

def PadicRootComparisonStatement : Prop :=
  ∀ (r s r' : ℕ) (a : Fin r → K) (aV : Fin 2 → K) (μ : K) (b : Fin s → K) (C m κ : ℚ),
    r ≤ r' → s ≤ r' → 2 ≤ r' → 0 ≤ m → C < m →
    (∀ i, 0 ≤ v (a i)) → (∀ i, 0 ≤ v (aV i)) → (∀ i, 0 ≤ v (b i)) →
    (∀ i, v (b i) ≤ (C : WithTop ℚ)) → (∀ j, ∃ i, a i = aV j) → v μ = (m : WithTop ℚ) →
    (∀ i, 1 ≤ i → i ≤ 2 → ((κ : ℚ) : WithTop ℚ) ≤ v (ps aV i - μ ^ i)) →
    (∀ i, 1 ≤ i → i ≤ r' → ((κ : ℚ) : WithTop ℚ) ≤ v (ps a i - ps b i)) →
    v (r'.factorial : K) + (((r' : ℚ) * m : ℚ) : WithTop ℚ) < ((κ : ℚ) : WithTop ℚ) → False

end NewtonIdentityPowerSums
end G
end PadicSections

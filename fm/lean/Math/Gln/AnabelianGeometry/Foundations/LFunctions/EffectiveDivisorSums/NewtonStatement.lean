import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace EffectiveDivisorNewtonIdentity

def effSum {R : Type} [CommRing R] {X : Type} (d : X → ℕ) (c : X → R) (n : ℕ) : R :=
  ∑ᶠ D ∈ {D : X →₀ ℕ | (D.sum fun x e => e * d x) = n}, D.prod fun x e => c x ^ e

def powSum {R : Type} [CommRing R] {X : Type} (d : X → ℕ) (c : X → R) (m : ℕ) : R :=
  ∑ᶠ x ∈ {x : X | d x ∣ m}, (d x : R) * c x ^ (m / d x)

def EulerProductNewtonIdentity : Prop :=
  ∀ (R : Type) [CommRing R] (X : Type) (d : X → ℕ) (c : X → R), (∀ x, 1 ≤ d x) →
    (∀ n : ℕ, {x : X | d x = n}.Finite) →
    effSum d c 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n →
      (n : R) * effSum d c n = ∑ m ∈ Finset.Icc 1 n, powSum d c m * effSum d c (n - m)

end EffectiveDivisorNewtonIdentity
end G
end PadicSections

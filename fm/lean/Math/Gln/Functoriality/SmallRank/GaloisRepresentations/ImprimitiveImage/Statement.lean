import Mathlib

namespace ImprimitiveImage

universe u

def WildPlace {F V Γ : Type u} [Field F] [AddCommGroup V] [Module F V] [Group Γ]
    (r : Representation F Γ V) (m l : ℕ) (J : Subgroup Γ) : Prop :=
  ∃ (e h : ℕ) (P : Subgroup J) (s : J) (ω : F),
    ((e = 1 ∧ m ^ 2 + 1 < l) ∨ (e.Prime ∧ m < e ∧ e * m ^ 2 < l)) ∧ 1 ≤ h ∧
    (∀ g ∈ P, ∃ k : ℕ, g ^ l ^ k = 1) ∧ (∀ g, ∃ a ∈ P, ∃ n : ℕ, g = a * s ^ n) ∧
    IsPrimitiveRoot ω (l ^ h - 1) ∧
    ∀ μ, Module.End.HasEigenvalue (r ((s : Γ) ^ e)) μ → ∃ n : ℕ → ℕ, (∀ j, n j ≤ e * (m - 1)) ∧
      μ = ω ^ ∑ j ∈ Finset.range h, n j * l ^ j

def Imprimitive : Prop :=
  ∀ (F V Γ ι : Type u) [Field F] [IsAlgClosed F] [AddCommGroup V] [Module F V] [Group Γ]
    (r : Representation F Γ V) (m l t q : ℕ) [CharP F l] (ζ : F) (x φ : Γ) (J : ι → Subgroup Γ),
    l.Prime → 2 ≤ m → Module.finrank F V = m → t.Prime → m < t → orderOf (q : ZMod t) = m →
    IsPrimitiveRoot ζ t → x ^ t = 1 → (∀ j : ℕ, Module.End.HasEigenvalue (r x) (ζ ^ q ^ j)) →
    φ * x * φ⁻¹ = x ^ q →
    (∀ v, (∃ t' : ℕ, t'.Prime ∧ m < t' ∧ (Nat.card (J v) = 1 ∨ Nat.card (J v) = t')) ∨
      WildPlace r m l (J v)) →
    (∀ σ : Γ →* Equiv.Perm (Fin m), (∀ v, ∀ g ∈ J v, σ g = 1) → σ φ = 1) →
    ¬ ∃ (b : Module.Basis (Fin m) F V) (σ : Γ →* Equiv.Perm (Fin m)),
      ∀ g i, r g (b i) ∈ Submodule.span F {b (σ g i)}

def AuxiliaryPrimeIndexChoice : Prop :=
  ∀ t₁ q₁ t₂ q₂ l : ℕ, t₂ ≠ t₁ → t₂ ≠ q₁ → q₂ ≠ t₁ → q₂ ≠ q₁ →
    (l ≠ q₁ ∧ l ≠ t₁) ∨ (l ≠ q₂ ∧ l ≠ t₂)

end ImprimitiveImage

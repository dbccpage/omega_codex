import Mathlib

namespace PadicSections.G

open scoped BigOperators

def FreeT1 : Prop :=
  ∀ (r n : ℕ) (P : Type) [Group P] [Fintype P], r.Prime → 2 < r → n ^ 4 < r →
    (∃ k : ℕ, Fintype.card P = r ^ k) →
    ∀ (d₁ d₂ : ℕ) (ρ₁ : P →* GL (Fin d₁) ℂ) (ρ₂ : P →* GL (Fin d₂) ℂ) (ζ : ℂ),
      IsPrimitiveRoot ζ r →
      (∀ y : P, ∃ f : Fin n → ℕ,
        (ρ₁ y : Matrix (Fin d₁) (Fin d₁) ℂ).trace - (ρ₂ y : Matrix (Fin d₂) (Fin d₂) ℂ).trace
          = ∑ i, ζ ^ f i) →
      ∃ la : Fin n → (P →* Multiplicative (ZMod r)), ∀ y : P,
        (ρ₁ y : Matrix (Fin d₁) (Fin d₁) ℂ).trace - (ρ₂ y : Matrix (Fin d₂) (Fin d₂) ℂ).trace
          = ∑ i, ζ ^ (Multiplicative.toAdd (la i y)).val

def FreeT2 : Prop :=
  ∀ (r n : ℕ) (P : Type) [Group P] [Fintype P] (A : Type) [AddCommGroup A] [Module (ZMod r) A]
    [Finite A], r.Prime → (n.factorial) ^ 2 < r →
    ∀ O : P → Multiset A, (∀ y, Multiset.card (O y) = n) →
      (∀ be : A →ₗ[ZMod r] ZMod r, ∃ la : Fin n → (P →* Multiplicative (ZMod r)),
        ∀ y, (O y).map be = (Finset.univ.val.map fun i => Multiplicative.toAdd (la i y))) →
      ∃ ka : Fin n → (P →* Multiplicative A),
        ∀ y, O y = (Finset.univ.val.map fun i => Multiplicative.toAdd (ka i y))

def HomEqOfValuesAmongHoms : Prop :=
  ∀ (r n : ℕ) (P : Type) [Group P] [Fintype P] (A : Type) [AddCommGroup A] [Module (ZMod r) A],
    r.Prime → n < r → ∀ (ka : Fin n → (P →* Multiplicative A)) (κ : P →* Multiplicative A),
      (∀ y, ∃ i, κ y = ka i y) → ∃ i, κ = ka i

def FreeT4 : Prop :=
  ∀ (r : ℕ) (G : Type) [Group G] (R : Subgroup G) [Finite R] (t x : G), r.Prime →
    (∃ k : ℕ, Nat.card R = r ^ k) → 0 < orderOf t → Nat.Coprime (orderOf t) r →
    (∀ g ∈ R, t * g * t⁻¹ ∈ R) →
    (∀ g ∈ R, ∃ h ∈ R, t * (x * g) * t⁻¹ = x * h) →
    ∃ g ∈ R, t * (x * g) = (x * g) * t

def FreeRat : Prop :=
  ∀ (p C : ℕ) (n₁ n₂ : ℤ) (a j : ℕ → ℕ), p.Prime → 0 < C → n₁ ≠ 0 → n₂ ≠ 0 →
    (∀ b, 0 < a b) → (∀ b, a b ∣ a (b + 1)) → (∀ M : ℕ, ∃ b, M < a b) →
    (∀ b, j b < a b) → (∀ b, j (b + 1) % a b = j b) →
    (∀ b, (((p ^ a b - 1) / Nat.gcd C (p ^ a b - 1) : ℕ) : ℤ) ∣ n₁ * (p : ℤ) ^ j b - n₂) →
    ∃ i : ℤ, (∀ b, (j b : ℤ) ≡ i [ZMOD (a b : ℤ)]) ∧ (n₁ : ℚ) * (p : ℚ) ^ i = n₂

def FreeL2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (φ : Fˣ →* Fˣ) (m : ℕ) (w₀ w₁ : F) (c : Fˣ),
    5 < Fintype.card F → 4 ≤ m → φ.ker.index = m → w₀ ≠ w₁ →
    ∃ a : F, ∃ ha : a ≠ 0, ∃ h₀ : w₀ - a ≠ 0, ∃ h₁ : w₁ - a ≠ 0,
      φ (Units.mk0 a ha) ≠ c ∧ φ (Units.mk0 (w₀ - a) h₀ / Units.mk0 (w₁ - a) h₁) ≠ 1

end PadicSections.G

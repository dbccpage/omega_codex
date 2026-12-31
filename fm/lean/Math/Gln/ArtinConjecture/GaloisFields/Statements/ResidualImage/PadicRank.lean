import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.ConjugateDistinct

set_option autoImplicit false

open scoped Classical
open DworkFamily.St (Fld AbsGaloisRat Gal Qb)
open ArtinGalois.Data (sqrtF)
namespace ArtinGalois.BNodes21

def CycOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (m1 m2 : AbsGaloisRat → ℚ_[p]), (∀ x y, m1 (x * y) = m1 x + m1 y) →
  (∀ x y, m2 (x * y) = m2 x + m2 y) → Continuous m1 → Continuous m2 →
  ∃ r1 r2 : ℚ_[p], (r1 ≠ 0 ∨ r2 ≠ 0) ∧ ∀ g, r1 * m1 g + r2 * m2 g = 0
def Indep2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a : ℚ), a < 0 → (¬ ∃ b : ℚ, b ^ 2 = a) →
  ∃ m1 m2 : AbsGaloisRat → ℚ_[p], (∀ x ∈ Gal (sqrtF a), ∀ y ∈ Gal (sqrtF a), m1 (x * y) = m1 x + m1 y) ∧
    (∀ x ∈ Gal (sqrtF a), ∀ y ∈ Gal (sqrtF a), m2 (x * y) = m2 x + m2 y) ∧
    ContinuousOn m1 (Gal (sqrtF a) : Set AbsGaloisRat) ∧ ContinuousOn m2 (Gal (sqrtF a) : Set AbsGaloisRat) ∧
    ∀ r1 r2 : ℚ_[p], (∀ g ∈ Gal (sqrtF a), r1 * m1 g + r2 * m2 g = 0) → r1 = 0 ∧ r2 = 0
def NonInv : Prop := ∀ (p : ℕ) [Fact p.Prime] (a : ℚ), a < 0 → (¬ ∃ b : ℚ, b ^ 2 = a) →
  ∃ (mu : AbsGaloisRat → ℚ_[p]) (c0 h : AbsGaloisRat), (∀ x ∈ Gal (sqrtF a), ∀ y ∈ Gal (sqrtF a), mu (x * y) = mu x + mu y) ∧
    ContinuousOn mu (Gal (sqrtF a) : Set AbsGaloisRat) ∧ RegularReciprocity.St.IsComplexConjugationElement c0 ∧ h ∈ Gal (sqrtF a) ∧ mu (c0 * h * c0⁻¹) ≠ mu h
def Rank2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (a : ℚ), a < 0 → (¬ ∃ b : ℚ, b ^ 2 = a) → ∀ l1 l2 l3 : AbsGaloisRat → ℚ_[p],
  (∀ x ∈ Gal (sqrtF a), ∀ y ∈ Gal (sqrtF a), l1 (x * y) = l1 x + l1 y) → ContinuousOn l1 (Gal (sqrtF a) : Set AbsGaloisRat) →
  (∀ x ∈ Gal (sqrtF a), ∀ y ∈ Gal (sqrtF a), l2 (x * y) = l2 x + l2 y) → ContinuousOn l2 (Gal (sqrtF a) : Set AbsGaloisRat) →
  (∀ x ∈ Gal (sqrtF a), ∀ y ∈ Gal (sqrtF a), l3 (x * y) = l3 x + l3 y) → ContinuousOn l3 (Gal (sqrtF a) : Set AbsGaloisRat) →
  ∃ α β γ : ℚ_[p], (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) ∧ ∀ h ∈ Gal (sqrtF a), α * l1 h + β * l2 h + γ * l3 h = 0
def CycPlus : Prop := ∀ (p : ℕ) [Fact p.Prime] (a : ℚ), a < 0 → (¬ ∃ b : ℚ, b ^ 2 = a) → ∃ κ : AbsGaloisRat → ℚ_[p],
  (∀ x ∈ Gal (sqrtF a), ∀ y ∈ Gal (sqrtF a), κ (x * y) = κ x + κ y) ∧ ContinuousOn κ (Gal (sqrtF a) : Set AbsGaloisRat) ∧
  (∃ h ∈ Gal (sqrtF a), κ h ≠ 0) ∧ ∀ c, RegularReciprocity.St.IsComplexConjugationElement c → ∀ h ∈ Gal (sqrtF a), κ (c * h * c⁻¹) = κ h
def AnticyclotomicRankOneOfRankTwo : Prop := Rank2 → CycPlus → ArtinGalois.BNodes18.AntiCycRank1
def NonInvariantOfIndependent : Prop := CycOne → Indep2 → NonInv
def AnticyclotomicOfNonInvariant : Prop := NonInv → ArtinGalois.BNodes16.AntiCyc

end ArtinGalois.BNodes21

import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace TwistedDigitSums

open Finset

def dg (l p b : ℕ) (a : ZMod (l ^ b)) : ℕ :=
  ((a * (p : ZMod (l ^ b))⁻¹).val * p) / l ^ b

def OrderModPrimePow₂ (l p b : ℕ) : ℕ := orderOf (p : ZMod (l ^ b))

def TwistedDigitOrbitSum {R : Type} [CommRing R] (l p b : ℕ) (Ph : ℕ → ℕ → R) (a a' : ZMod (l ^ b)) : R :=
  ∑ i ∈ range (OrderModPrimePow₂ l p b), (p : R) ^ i *
    Ph (dg l p b (a * ((p : ZMod (l ^ b))⁻¹) ^ i)) (dg l p b (a' * ((p : ZMod (l ^ b))⁻¹) ^ i))

def TwistedDigitSumHypotheses (R : Type) [CommRing R] (l p b0 : ℕ) (Ph : ℕ → ℕ → R) : Prop :=
  (p : R) ^ OrderModPrimePow₂ l p b0 = 1 ∧
  (∀ i : ℕ, (p : ZMod (l ^ b0)) ^ i = -1 → (p : R) ^ i = 1) ∧
  (∀ d e : ℕ, d ≤ p - 1 → e ≤ p - 1 → Ph (p - 1 - d) (p - 1 - e) = Ph d e) ∧
  ∀ b : ℕ, b0 ≤ b → ∀ a₁ a₂ c₁ c₂ : ZMod (l ^ b), a₁ ≠ 0 → a₂ ≠ 0 → c₁ ≠ 0 → c₂ ≠ 0 →
    TwistedDigitOrbitSum l p b Ph a₁ c₁ - TwistedDigitOrbitSum l p b Ph a₁ c₂ - TwistedDigitOrbitSum l p b Ph a₂ c₁ + TwistedDigitOrbitSum l p b Ph a₂ c₂ = 0

def IsDigitSeparableKernel (R : Type) [CommRing R] (p : ℕ) (Ph : ℕ → ℕ → R) : Prop :=
  ∀ d e : ℕ, d ≤ p - 1 → e ≤ p - 1 → Ph d e - Ph d 0 - Ph 0 e + Ph 0 0 = 0

def TwistedDigitSumPrimeConditions (l p r : ℕ) : Prop :=
  l.Prime ∧ p.Prime ∧ p ≠ l ∧ r.Prime ∧ 5 ≤ r ∧ Nat.Coprime r (l * (l - 1) * p * (p - 1))

def DigitSumSeparabilityAt (l p r v : ℕ) : Prop :=
  ∀ b0 : ℕ, 1 ≤ b0 → ∀ Ph : ℕ → ℕ → ZMod (r ^ v), TwistedDigitSumHypotheses (ZMod (r ^ v)) l p b0 Ph →
    IsDigitSeparableKernel (ZMod (r ^ v)) p Ph

def DigitSumSeparability : Prop := ∀ l p r v : ℕ, TwistedDigitSumPrimeConditions l p r → 1 ≤ v → DigitSumSeparabilityAt l p r v

def DigitSumSeparabilityPrime : Prop := ∀ l p r : ℕ, TwistedDigitSumPrimeConditions l p r → DigitSumSeparabilityAt l p r 1

def DigitSumSeparabilitySucc : Prop := ∀ l p r v : ℕ, TwistedDigitSumPrimeConditions l p r → 1 ≤ v → DigitSumSeparabilityAt l p r 1 → DigitSumSeparabilityAt l p r v →
  DigitSumSeparabilityAt l p r (v + 1)

theorem digitSumSeparability_of (h1 : DigitSumSeparabilityPrime) (hv : DigitSumSeparabilitySucc) : DigitSumSeparability := by
  intro l p r v hs hv1
  induction v, hv1 using Nat.le_induction with
  | base => exact h1 l p r hs
  | succ n hn ih => exact hv l p r n hs hn (h1 l p r hs) ih

end TwistedDigitSums
end G
end PadicSections

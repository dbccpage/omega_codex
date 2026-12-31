import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.JacobiSums.Valuations

noncomputable section

namespace PadicSections
namespace G
namespace BrumerPadicLogarithms

open Classical Filter NumberField

def CayleyLevelCondition {k : Type} [Field k] (p n : ℕ) (a θ : k) (R : ℕ) : Prop :=
  ∃ (g : k → k) (r : k → ℕ), (∀ ζ : k, ζ ^ 2 ^ n = a ∨ ζ ^ 2 ^ n = a ^ 3 →
      g ζ ^ 2 ^ (n + 3) * (1 - ζ) = 1 - ζ * θ ∧ g ζ ^ p = (ζ ^ p) ^ r ζ * g (ζ ^ p)) ∧
    R = ∑ᶠ ζ ∈ {ζ : k | ζ ^ 2 ^ n = a ∨ ζ ^ 2 ^ n = a ^ 3}, r ζ

def IsPrimeFieldSquareRootTower {k : Type} [Field k] (p : ℕ) (θ : ℕ → k) : Prop :=
  ∀ n, θ n ≠ 0 ∧ θ n ^ p = θ n ∧ θ (n + 1) ^ 2 = θ n

def CayleyExponentSumDivisible {k : Type} [Field k] (p : ℕ) (a : k) (θ θ' : ℕ → k) : Prop :=
  ∀ n, ∃ R R' : ℕ, CayleyLevelCondition p n a (θ n) R ∧ CayleyLevelCondition p n a (θ' n) R' ∧ 2 ^ (n + 3) ∣ R + R'

def Sep2 : Prop := ForAlgClosedCharOneModFour fun p k _ => ∀ θ θ' : ℕ → k, p % 8 = 1 → IsPrimeFieldSquareRootTower p θ → IsPrimeFieldSquareRootTower p θ' →
  (∀ a : k, a ^ 4 = -1 → CayleyExponentSumDivisible p a θ θ') → θ 0 * θ' 0 = 1 ∧ θ 0 ^ 3 = 1

def CgL (p : ℕ) {k : Type} [Field k] (κ : ℕ) (c : Fin 6 → ℤ) (b : Fin 6 → k) : Prop :=
  ∀ n : ℕ, ∀ᶠ j : ℕ in atTop, (2 : ℤ) ^ (n + j) ∣ ∑ i, c i * CoeffSumOverRoots κ (b i) (JacobiSumElement k p ^ 2 ^ j)

def F3c : Prop := ForAlgClosedCharOneModFour fun p k _ => ∀ (a : k) (θ θ' : ℕ → k) (e m : ℕ), a ^ 4 = -1 → IsPrimeFieldSquareRootTower p θ → IsPrimeFieldSquareRootTower p θ' →
  CayleyExponentSumDivisible p a θ θ' → p = 8 * 2 ^ e * m + 1 → Odd m →
    CgL p (2 ^ e) ![1, 1, 1, 1, -2, -2] ![a * θ 0, a ^ 3 * θ 0, a * θ' 0, a ^ 3 * θ' 0, a, a ^ 3]

def F4c : Prop := ForAlgClosedCharOneModFour fun p k _ => ∃ (L : Type) (_ : Field L) (_ : CharZero L) (ω : kˣ → L), ω 1 = 1 ∧
  (∀ x y : kˣ, x ^ p = x → y ^ p = y → ω (x * y) = ω x * ω y ∧ (ω x = ω y → x = y)) ∧
  ∀ (κ m : ℕ) (c : Fin 6 → ℤ) (b : Fin 6 → kˣ), p = 2 * κ * m + 1 → (∀ i, b i ^ m = -1) → ∑ i, c i = 0 →
    CgL p κ c (fun i => (b i : k)) → ∑ i, (c i : L) * ((1 + ω (b i)) / (1 - ω (b i))) = 0

def Γ {L : Type} [Field L] (t : L) : L := (1 + t) / (1 - t)

def F5 : Prop := ∀ (L : Type) [Field L] [CharZero L] (z x y : L) (m : ℕ), z ^ 4 = -1 → Odd m → x ^ m = 1 → y ^ m = 1 →
  (∀ a, a = z ∨ a = -z → Γ (a * x) + Γ (a ^ 3 * x) + Γ (a * y) + Γ (a ^ 3 * y) = 2 * Γ a + 2 * Γ (a ^ 3)) →
    x * y = 1 ∧ x ^ 3 = 1

def CayleyMapReduction : Prop := F1 → F2 → F3c
def CayleyMapJacobiSumReduction : Prop := BrV → B0 → F1 → JacobiSumValuations → F4c
def Sep2Of : Prop := F3c → F4c → F5 → Sep2

end BrumerPadicLogarithms
end G
end PadicSections

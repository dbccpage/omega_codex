import Gln.AnabelianGeometry.Foundations.NumberFields.JacobiSums.Valuations

noncomputable section

namespace PadicSections
namespace G
namespace BrumerPadicLogarithms

open Classical Filter NumberField

def Lev1 {k : Type} [Field k] (p n : ℕ) (θ : k) : Prop := ∃ (g : k → k) (r : k → ℕ), (∀ ζ, ζ ^ 2 ^ n = -1 → g ζ ^ 2 ^ (n + 1) * (1 - ζ) = 1 - ζ * θ ∧ g ζ ^ p = (ζ ^ p) ^ r ζ * g (ζ ^ p)) ∧
  2 ^ (n + 1) ∣ ∑ᶠ ζ ∈ {ζ : k | ζ ^ 2 ^ n = -1}, r ζ
def IsPrimeFieldSqrtSequence {k : Type} [Field k] (p : ℕ) (θ : ℕ → k) : Prop := ∀ n, θ n ≠ 0 ∧ θ n ^ p = θ n ∧ θ (n + 1) ^ 2 = θ n ∧ Lev1 p n (θ n)
def PrimeFieldSqrtSequenceStartsAtOne : Prop := ForAlgClosedCharOneModFour fun p k _ => ∀ θ : ℕ → k, IsPrimeFieldSqrtSequence p θ → θ 0 = 1
def F3b : Prop := ForAlgClosedCharOneModFour fun p k _ => ∀ (θ : ℕ → k) (e m : ℕ), IsPrimeFieldSqrtSequence p θ → p = 2 * 2 ^ e * m + 1 → Odd m → JacobiPowersTwoAdicCongruent p (2 ^ e) (-θ 0) (-1)
def F4b : Prop := ForAlgClosedCharOneModFour fun p k _ => ∀ (κ m : ℕ) (a b : k), p = 2 * κ * m + 1 → a ^ m = -1 → b ^ m = -1 → JacobiPowersTwoAdicCongruent p κ a b → a = b
def JacobiSeparationFirstImplication : Prop := F1 → F2 → F3b
def JacobiSeparationSecondImplication : Prop := BrV → B0 → F1 → JacobiSumValuations → F4b
def Sep1Of : Prop := F3b → F4b → PrimeFieldSqrtSequenceStartsAtOne

end BrumerPadicLogarithms
end G
end PadicSections

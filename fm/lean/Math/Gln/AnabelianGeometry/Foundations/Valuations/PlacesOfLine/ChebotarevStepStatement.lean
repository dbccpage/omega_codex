import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.ArithmeticStepStatement

noncomputable section

namespace PadicSections
namespace G
namespace ChebotarevFiniteFieldSplit

open HE LineArithmeticStep Polynomial

variable {A : Type} [Field A]

def fz (w₀ : A) (w₁ : Option A) (z : A) : A := (w₀ - z) / w₁.elim 1 fun w => w - z

def FrobeniusConjugateProduct (q s : ℕ) (w₀ : A) (w₁ : Option A) (z : A) : A :=
  ∏ j ∈ Finset.range s, fz (w₀ ^ (q ^ j)) (w₁.map fun w => w ^ (q ^ j)) z

def gq (q d : ℕ) (a : A) : Polynomial A := ∏ i ∈ Finset.range d, (X - C (a ^ (q ^ i)))

def Orb (q d : ℕ) (a : A) : Prop :=
  1 ≤ d ∧ a ^ (q ^ d) = a ∧ ∀ i, 0 < i → i < d → a ^ (q ^ i) ≠ a

def Avoid (q d : ℕ) (a w₀ : A) (w₁ : Option A) : Prop :=
  ∀ i < d, a ^ (q ^ i) ≠ w₀ ∧ ∀ w ∈ w₁, a ^ (q ^ i) ≠ w

def FiniteFieldSymbolIdentity : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l → ∀ f : ℕ, 1 ≤ f → ∀ b : ℕ, l ^ b ∣ p ^ f - 1 →
    ∀ s : ℕ, 1 ≤ s → ∀ (w₀ : RatFuncZModClosure p) (w₁ : Option (RatFuncZModClosure p)), w₀ ^ ((p ^ f) ^ s) = w₀ →
    (∀ w ∈ w₁, w ^ ((p ^ f) ^ s) = w) →
    ∀ (a a' : RatFuncZModClosure p) (d d' : ℕ), Orb (p ^ f) d a → Orb (p ^ f) d' a' → s ∣ d → s ∣ d' →
      ¬ l ∣ d' → d ≡ d' [MOD l ^ b] → Avoid (p ^ f) d a w₀ w₁ → Avoid (p ^ f) d' a' w₀ w₁ →
      FrobeniusConjugateProduct (p ^ f) s w₀ w₁ a ^ (((p ^ f) ^ d - 1) / l ^ b) ≠
        FrobeniusConjugateProduct (p ^ f) s w₀ w₁ a' ^ (((p ^ f) ^ d' - 1) / l ^ b) →
      ¬ COneLPart l (hv p (gq (p ^ f) d a) (gq (p ^ f) d' a') w₀)
        ((w₁.map (hv p (gq (p ^ f) d a) (gq (p ^ f) d' a'))).getD 1)

def SplitOff (p : ℕ) [Fact p.Prime] (N : Subgroup (RatFuncZModGaloisGroup p))
    (Si : Set (ValuationSubring (RatFunc (ZMod p)))) (q d : ℕ) (a : RatFuncZModClosure p) : Prop :=
  ∀ i < d, ∀ W : ValuationSubring (RatFuncZModClosure p), W.valuation (cX p - a ^ (q ^ i)) < 1 →
    W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)) ∉ Si ∧
    DecompositionGroupsClosure p (W.comap (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p))) ≤ N

def ChebotarevTwoPoints : Prop :=
  WeakChebotarevFunctionField → ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
    ∀ k' : Subfield (RatFuncZModClosure p), (k' : Set (RatFuncZModClosure p)) ⊆ kA p →
    (∀ a : ℕ, ∃ z ∈ k', IsPrimitiveRoot z (l ^ a)) →
    ∀ N : Subgroup (RatFuncZModGaloisGroup p), IsOpenNormalSubgroup N →
    ∀ Si : Set (ValuationSubring (RatFunc (ZMod p))), Si.Finite →
    ∀ w₀ ∈ kA p, ∀ w₁ : Option (RatFuncZModClosure p), (∀ w ∈ w₁, w ∈ kA p ∧ ¬ Conj p k' w₀ w) →
    ∃ (f b s d d' : ℕ) (a a' : RatFuncZModClosure p), 1 ≤ f ∧ (∀ x ∈ kA p, x ^ (p ^ f) = x → x ∈ k') ∧
      l ^ b ∣ p ^ f - 1 ∧ 1 ≤ s ∧ w₀ ^ ((p ^ f) ^ s) = w₀ ∧ (∀ w ∈ w₁, w ^ ((p ^ f) ^ s) = w) ∧
      Orb (p ^ f) d a ∧ Orb (p ^ f) d' a' ∧ s ∣ d ∧ s ∣ d' ∧ ¬ l ∣ d' ∧ d ≡ d' [MOD l ^ b] ∧
      Avoid (p ^ f) d a w₀ w₁ ∧ Avoid (p ^ f) d' a' w₀ w₁ ∧
      FrobeniusConjugateProduct (p ^ f) s w₀ w₁ a ^ (((p ^ f) ^ d - 1) / l ^ b) ≠
        FrobeniusConjugateProduct (p ^ f) s w₀ w₁ a' ^ (((p ^ f) ^ d' - 1) / l ^ b) ∧
      SplitOff p N Si (p ^ f) d a ∧ SplitOff p N Si (p ^ f) d' a'

end ChebotarevFiniteFieldSplit
end G
end PadicSections

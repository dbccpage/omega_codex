import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def IsOddCharFunctionField (p : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F] : Prop :=
  IsAlgClosed k ∧ CharP k p ∧ p.Prime ∧ p ≠ 2 ∧ B.IsFunField k F

def ExactFormPthPowerInvariance (p : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
    ∀ (G Du : HDiv k F) (u : F), u ≠ 0 → IsDivOf k F u Du →
      (HasExactFormDivisorGe (G + (p : ℤ) • Du) ↔ HasExactFormDivisorGe G)

def ExactFormValuationGap (p : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
    ∀ (V : HPlace k F) (t g : F), IsUnif V t → ∀ (a : ℤ) (h : F),
      dd (k := k) g = h • dd (k := k) t →
      V.1.valuation h ≤ V.1.valuation t ^ ((p : ℤ) * a - 1) →
      V.1.valuation h ≤ V.1.valuation t ^ ((p : ℤ) * a)

def ExactFormRemovePoint (p : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
    ∀ (G : HDiv k F) (w : HPlace k F), (p : ℤ) ∣ G w →
      (HasExactFormDivisorGe (G - Finsupp.single w 1) ↔ HasExactFormDivisorGe G)

def GoodPairAddCommonPoint (p l n : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
    ∀ (A B D : HDiv k F) (w : HPlace k F), A w = 0 → B w = 0 →
      (NoExactFormTriple p l n (A + Finsupp.single w 1) (B + Finsupp.single w 1) D ↔ NoExactFormTriple p l n A B D)

def NoGoodPairOfExactForm (p l n : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F → p < n → 2 ≤ l →
    ∀ D : HDiv k F, WTh p D → HasNoGoodReducedPair p l n D

def GeneralReducedMember (p : ℕ) : Prop :=
  ∀ (k F : Type) [Field k] [Field F] [Algebra k F], IsOddCharFunctionField p k F →
    ∀ g : ℤ, IsGenus k F g → ∀ G : HDiv k F, 2 * g + 1 ≤ G.deg →
    ∀ (N : ℕ) (b : Module.Basis (Fin N) k (LSp G)) (Φ : MvPolynomial (Fin N) k), Φ ≠ 0 →
    ∀ Z : Finset (HPlace k F),
    ∃ (x : Fin N → k) (E : HDiv k F), MvPolynomial.eval x Φ ≠ 0 ∧
      IsDivOf k F ((∑ i, x i • b i : LSp G) : F) E ∧
      (∀ V, (E + G) V = 0 ∨ (E + G) V = 1) ∧ ∀ V ∈ Z, (E + G) V = 0

structure ExactFormInputs (p : ℕ) : Prop where
  w0 : ExactFormPthPowerInvariance p
  w1l : ExactFormValuationGap p
  w4 : GeneralReducedMember p

def ExactFormBasicProperties (p l n : ℕ) : Prop :=
  ExactFormPthPowerInvariance p ∧ ExactFormRemovePoint p ∧ GoodPairAddCommonPoint p l n ∧ NoGoodPairOfExactForm p l n ∧ GeneralReducedMember p

end G
end PadicSections

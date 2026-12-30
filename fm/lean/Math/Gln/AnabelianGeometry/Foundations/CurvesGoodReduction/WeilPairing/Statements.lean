import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs

universe u

namespace PadicSections
namespace V

open B

def WeilReciprocity₂ : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ (f h : F) (D E : HDiv k F), f ≠ 0 → h ≠ 0 → IsDivOf k F f D →
    IsDivOf k F h E → Disjoint D.support E.support → ∀ a b : k, IsValueOnDivisor f E a →
      IsValueOnDivisor h D b → a = b

def DivisorMovingLemma₂ : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ (D : HDiv k F) (S : Finset (HPlace k F)), ∃ (h : F) (E : HDiv k F),
    h ≠ 0 ∧ IsDivOf k F h E ∧ ∀ V ∈ S, (D + E) V = 0

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

noncomputable abbrev DegreeZeroClass (D : DegreeZeroDivisors k F) : PicardZero k F := QuotientAddGroup.mk D

def IsWeilPairingOfLevel (N : ℕ) (e : PicardZero k F → PicardZero k F → k) : Prop :=
  ∀ (D D' : DegreeZeroDivisors k F) (f f' : F) (a b : k), f ≠ 0 → f' ≠ 0 →
    IsDivOf k F f (N • (D : HDiv k F)) → IsDivOf k F f' (N • (D' : HDiv k F)) →
    Disjoint (D : HDiv k F).support (D' : HDiv k F).support → IsValueOnDivisor f D' a →
    IsValueOnDivisor f' D b → e (DegreeZeroClass D) (DegreeZeroClass D') = a / b

def WeilPairingProperties₂ (N : ℕ) (e : PicardZero k F → PicardZero k F → k) : Prop :=
  (∀ x y : PicardZero k F, N • x = 0 → N • y = 0 → e x y ^ N = 1) ∧
  (∀ x x' y : PicardZero k F, N • x = 0 → N • x' = 0 → N • y = 0 → e (x + x') y = e x y * e x' y) ∧
  (∀ x y : PicardZero k F, N • x = 0 → N • y = 0 → e y x = (e x y)⁻¹) ∧
  ∀ (hd : PlaceDegreeAutInvariant.{u}) (s : ConstantPreservingAut₃ k F) (τ : k ≃+* k), ActsOnConstantsBy s τ →
    ∀ x y : PicardZero k F, N • x = 0 → N • y = 0 →
      e (PicardZero.push hd s x) (PicardZero.push hd s y) = τ (e x y)

def WeilPairingExists₂ : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 →
    ∃ e : PicardZero k F → PicardZero k F → k, IsWeilPairingOfLevel N e ∧ WeilPairingProperties₂ N e

def WeilPairingGaloisFormula : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 → ∀ e : PicardZero k F → PicardZero k F → k,
    IsWeilPairingOfLevel N e → ∀ (hd : PlaceDegreeAutInvariant.{u}) (s : ConstantPreservingAut₃ k F) (τ : k ≃+* k), ActsOnConstantsBy s τ →
    ∀ (D E B : DegreeZeroDivisors k F) (f : F), f ≠ 0 → IsDivOf k F f (N • (D : HDiv k F)) →
      HDiv.push s (D : HDiv k F) = D → s.σ f = f → HDiv.push s (E : HDiv k F) = E →
      Disjoint (D : HDiv k F).support (E : HDiv k F).support → N • DegreeZeroClass B = DegreeZeroClass E →
      ∃ β : k, β ≠ 0 ∧ (∀ z : k, IsValueOnDivisor f E z → β ^ N = z) ∧
        e (DegreeZeroClass D) (PicardZero.push hd s (DegreeZeroClass B) - DegreeZeroClass B) = τ β / β

def WeilPairingPerfect₂ : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ N : ℕ, 1 ≤ N → (N : k) ≠ 0 → ∀ e : PicardZero k F → PicardZero k F → k,
    IsWeilPairingOfLevel N e → ∀ x : PicardZero k F, N • x = 0 → x ≠ 0 → ∃ y : PicardZero k F, N • y = 0 ∧ e x y ≠ 1

def WeilPairingLevelCompat : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ N N₁ : ℕ, 1 ≤ N → 1 ≤ N₁ → ((N * N₁ : ℕ) : k) ≠ 0 →
    ∀ e e₁ : PicardZero k F → PicardZero k F → k, IsWeilPairingOfLevel N e → IsWeilPairingOfLevel (N * N₁) e₁ →
      ∀ x y : PicardZero k F, N • x = 0 → (N * N₁) • y = 0 → e₁ x y = e x (N₁ • y)

end V
end PadicSections

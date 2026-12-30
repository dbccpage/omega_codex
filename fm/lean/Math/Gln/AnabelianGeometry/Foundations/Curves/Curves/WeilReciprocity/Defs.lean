import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.Statements

universe u

namespace PadicSections
namespace K

open B V

def MemRiemannRochSpaceIff : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F] (X : HDiv k F)
  (a : F), a ∈ LSp X ↔ InL X a

def RiemannRochSpaceFiniteDim : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ X : HDiv k F, FiniteDimensional k (LSp X)

def DimAddPlaceLeSucc : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ (X : HDiv k F) (P : HPlace k F),
    Module.finrank k (LSp (X + Finsupp.single P 1)) ≤ Module.finrank k (LSp X) + 1

def ExistsNonspecialDegreeGenusSubOne : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∃ (g : ℕ) (D : HDiv k F), IsGenus k F g ∧ LSp D = ⊥ ∧ D.deg + 1 = g

def ExistsDivisorDimAddEqDegree : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∃ D : HDiv k F, ∀ E : HDiv k F, 0 ≤ E →
    (Module.finrank k (LSp (D + E)) : ℤ) = E.deg

def OrderConditionMul : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F] (X Y : HDiv k F)
  (a b : F), InL X a → InL Y b → InL (X + Y) (a * b)

def MulMapsRiemannRochSpaceOnto : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F] (f : F)
  (E X : HDiv k F) (a : F), IsDivOf k F f E → (InL (X - E) (f * a) ↔ InL X a)

def SubValueMemRiemannRochSpace : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F]
  (X : HDiv k F) (f : F) (P : HPlace k F) (c : k), 0 ≤ X → InL X f → X P = 0 →
    IsValueAtPlace P f c → InL (X - Finsupp.single P 1) (f - algebraMap k F c)

def ValueOnDivisorLaws : Prop := ∀ (k F : Type u) [Field k] [Field F] [Algebra k F] (f : F),
  (∀ (D E : HDiv k F) (z w : k), IsValueOnDivisor f D z → IsValueOnDivisor f E w → IsValueOnDivisor f (D + E) (z * w)) ∧
  (∀ (D : HDiv k F) (z : k), IsValueOnDivisor f D z → IsValueOnDivisor f (-D) z⁻¹) ∧
  (∀ (D : HDiv k F) (z w : k), IsValueOnDivisor f D z → IsValueOnDivisor f D w → z = w) ∧
  (∀ (ps : List (HPlace k F)) (c : HPlace k F → k), (∀ P ∈ ps, IsValueAtPlace P f (c P) ∧ c P ≠ 0) →
    IsValueOnDivisor f (ps.map fun P => Finsupp.single P (1 : ℤ)).sum (ps.map c).prod)

def FlagPreservingDeterminant : Prop := ∀ (k V W : Type u) [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W] (n : ℕ)
  (Vs : ℕ → Submodule k V) (Ws : ℕ → Submodule k W) (c : ℕ → k) (T T' : V →ₗ[k] W),
  Vs 0 = ⊤ → Ws 0 = ⊤ → (∀ i < n, Vs (i + 1) ≤ Vs i ∧ Ws (i + 1) ≤ Ws i) →
  (∀ i < n, Module.finrank k (Vs i) = Module.finrank k (Vs (i + 1)) + 1 ∧
    Module.finrank k (Ws i) = Module.finrank k (Ws (i + 1)) + 1) →
  Module.finrank k (Vs n) = Module.finrank k (Ws n) →
  (∀ i ≤ n, ∀ x ∈ Vs i, T x ∈ Ws i ∧ T' x ∈ Ws i) →
  (∀ i < n, ∀ x ∈ Vs i, T x - c i • T' x ∈ Ws (i + 1)) →
  (∀ i < n, ∀ x ∈ Vs i, T' x ∈ Ws (i + 1) → x ∈ Vs (i + 1)) →
  (∀ x ∈ Vs n, T x = T' x) → (∀ x ∈ Vs n, T' x = 0 → x = 0) →
  ∃ e : V ≃ₗ[k] W, e.toLinearMap = T' ∧
    LinearMap.det (e.symm.toLinearMap ∘ₗ T) = ∏ i ∈ Finset.range n, c i

def DeterminantEqValueOnDivisor : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ (D Fd G Z : HDiv k F) (f γ : F) (z : k),
  (∀ E : HDiv k F, 0 ≤ E → (Module.finrank k (LSp (D + E)) : ℤ) = E.deg) →
  0 ≤ Fd → 0 ≤ G → 0 ≤ Z → InL Fd f → γ ≠ 0 → IsDivOf k F γ (Z - G) →
  (∀ V ∈ Z.support, Fd V = 0) → IsValueOnDivisor f Z z →
  ∀ T T' : (LSp (D + G) × LSp (D + Fd)) →ₗ[k] LSp (D + Fd + G),
  (∀ a b, ((T (a, b) : LSp (D + Fd + G)) : F) = f * (a : F) + γ * (b : F)) →
  (∀ a b, ((T' (a, b) : LSp (D + Fd + G)) : F) = (a : F) + γ * (b : F)) →
  ∃ e : (LSp (D + G) × LSp (D + Fd)) ≃ₗ[k] LSp (D + Fd + G), e.toLinearMap = T' ∧
    LinearMap.det (e.symm.toLinearMap ∘ₗ T) = z

def ExistsValueOnDivisor : Prop := ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsFunField k F → ∀ (f : F) (D : HDiv k F), (∀ V ∈ D.support, V.1.valuation f = 1) →
    ∃ z : k, IsValueOnDivisor f D z

def WeilReciprocityOfDeterminant : Prop := MemRiemannRochSpaceIff.{u} → RiemannRochSpaceFiniteDim.{u} → ExistsDivisorDimAddEqDegree.{u} →
  OrderConditionMul.{u} → ValueOnDivisorLaws.{u} → ExistsValueOnDivisor.{u} → DeterminantEqValueOnDivisor.{u} → WeilReciprocity₂.{u}

end K
end PadicSections

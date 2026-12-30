import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PointsReconstruction.SupportBijection

namespace PadicSections
namespace G
open B

structure KummerRelation {F F' : Type} [Field F] [Field F'] (n : ℕ) (R : F → F' → Prop) : Prop where
  ne : ∀ f f', R f f' → f ≠ 0 ∧ f' ≠ 0
  tot : ∀ f : F, f ≠ 0 → ∃ f', R f f'
  tot' : ∀ f' : F', f' ≠ 0 → ∃ f, R f f'
  mul : ∀ f f' g g', R f f' → R g g' → R (f * g) (f' * g')
  pow : ∀ f f', R f f' → ((∃ y : F, f = y ^ n) ↔ ∃ y' : F', f' = y' ^ n)

def AdditiveGroupProposition : Prop :=
  ∀ (k W : Type) [Field k] [IsAlgClosed k] (p s : ℕ) [CharP k p], p.Prime → 1 ≤ s →
    ∀ [AddCommGroup W] [Module k W] [FiniteDimensional k W] [Nontrivial W] (T : W ≃+ W),
      (∀ (c : k) (v : W), T (c • v) = c ^ (p ^ s) • T v) → ∃ v : W, v ≠ 0 ∧ T v = v

def InfinitelyManyPlaces : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    Infinite (HPlace k F)

def KummerExtensionDivisorDivisibility : Prop :=
  ∀ (k F F₁ : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field F₁]
    [Algebra k F₁] [Algebra F F₁] [IsScalarTower k F F₁] (l : ℕ), l.Prime → (l : k) ≠ 0 →
    IsFunField k F → ∀ (h : F) (y : F₁), h ≠ 0 → (¬ ∃ z : F, h = z ^ l) →
    y ^ l = algebraMap F F₁ h → IntermediateField.adjoin F {y} = ⊤ →
    ∀ (f : F) (D Dh : HDiv k F), f ≠ 0 → IsDivOf k F f D → IsDivOf k F h Dh →
      (algebraMap F F₁ f ∈ AUl k F₁ l ↔ (DivisorReductionMod k F l D).support ⊆ (DivisorReductionMod k F l Dh).support)

def DivisorModIsoOfKummerRelation : Prop :=
  ∀ (k F k' F' : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field k']
    [IsAlgClosed k'] [Field F'] [Algebra k' F'] (l : ℕ) [Fact l.Prime], (l : k) ≠ 0 →
    (l : k') ≠ 0 → IsFunField k F → IsFunField k' F' → ∀ R : F → F' → Prop, KummerRelation l R →
      ConditionAtPrimeL (k := k) (k' := k') l R → DegreeZeroDivisorModIso (k := k) (k' := k') l R

end G
end PadicSections

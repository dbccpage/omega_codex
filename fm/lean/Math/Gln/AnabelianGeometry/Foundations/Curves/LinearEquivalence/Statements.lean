import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Defs

namespace PadicSections
namespace G

open B

def ReducedPrincipalDivisorsGenerate : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    Prin k F = AddSubgroup.closure {D | IsReducedDivisor₂ D ∧ D ∈ Prin k F}

def OrdinarityCriterion : Prop :=
  ∀ (l : ℕ), l.Prime → l ≠ 2 → ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
    IsFunField k F → ∀ BB : HDiv k F, IsHalfCanonicalDivisor BB → ∀ (N : DisjointReducedDivisorNormalForm l k F) (D : HDiv k F),
      (∃ f : F, f ≠ 0 ∧ IsDivOf k F f (N.sum + (l : ℤ) • D)) →
      (IsNewPartOrdinary l BB (N.sum + (l : ℤ) • D) ↔ ∀ j : ℕ, 1 ≤ j → 2 * j < l → ¬ HasNonzeroRiemannRochSpace BB (N.M D j))

def ExistsNormalFormAvoiding : Prop :=
  ∀ (l : ℕ), l.Prime → l ≠ 2 → ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
    IsFunField k F → ∀ BB : HDiv k F, IsHalfCanonicalDivisor BB → ∀ (m Z : HDiv k F), m.deg = 0 → ¬ HasNonzeroRiemannRochSpace BB m →
      ∃ N : DisjointReducedDivisorNormalForm l k F, N.E 1 ≠ 0 ∧ N.IsDisjointFromSupport Z ∧
        (∃ f : F, f ≠ 0 ∧ IsDivOf k F f (N.sum + (l : ℤ) • m)) ∧
        ∀ j : ℕ, 1 ≤ j → 2 * j < l → ¬ HasNonzeroRiemannRochSpace BB (N.M m j)

def NonprincipalTranslateSeparates : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
    IsFunField k F → ∀ BB : HDiv k F, IsHalfCanonicalDivisor BB → ∀ t : HDiv k F, t.deg = 0 → t ∉ Prin k F →
      ∃ m : HDiv k F, m.deg = 0 ∧ ¬ HasNonzeroRiemannRochSpace BB m ∧ HasNonzeroRiemannRochSpace BB (m + t)

def NonzeroFunctionHasDivisor : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D

def PrincipalDivisorDegreeZeroAlgClosed : Prop :=
  ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ D ∈ Prin k F, D.deg = 0

def PlaceBijectionPreservesDegree : Prop :=
  ∀ (k F k' F' : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Field k']
    [IsAlgClosed k'] [Field F'] [Algebra k' F'], IsFunField k F → IsFunField k' F' →
    ∀ (β : HPlace k F ≃ HPlace k' F') (X : HDiv k F), HDiv.deg (Finsupp.domCongr β X) = X.deg

def PlaceBijectionPreservesReduced : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (β : HPlace k F ≃ HPlace k' F') (X : HDiv k F), IsReducedDivisor₂ X → IsReducedDivisor₂ (Finsupp.domCongr β X)

def NormalFormPullback : Prop :=
  ∀ (l : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
    [Algebra k' F'] (β : HPlace k F ≃ HPlace k' F'),
    (∀ X : HDiv k F, HDiv.deg (Finsupp.domCongr β X) = X.deg) →
    ∀ N' : DisjointReducedDivisorNormalForm l k' F', ∃ N : DisjointReducedDivisorNormalForm l k F, Finsupp.domCongr β N.sum = N'.sum ∧
      (∀ (D : HDiv k F) (j : ℕ), Finsupp.domCongr β (N.M D j) = N'.M (Finsupp.domCongr β D) j) ∧
      (N'.E 1 ≠ 0 → N.E 1 ≠ 0) ∧ ∀ X : HDiv k F, N'.IsDisjointFromSupport (Finsupp.domCongr β X) → N.IsDisjointFromSupport X

def NormalFormAddReduced : Prop :=
  ∀ (l : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F], 3 ≤ l →
    ∀ (N : DisjointReducedDivisorNormalForm l k F) (E0 : HDiv k F), IsReducedDivisor₂ E0 → E0.deg = 0 → N.IsDisjointFromSupport E0 →
      ∃ N1 : DisjointReducedDivisorNormalForm l k F, N1.sum = N.sum + E0 ∧
        (∀ (D : HDiv k F) (j : ℕ), 1 ≤ j → 2 * j < l → N1.M D j = N.M D j) ∧
        (N.E 1 ≠ 0 → N1.E 1 ≠ 0)

def NormalFormFirstRoundedSum : Prop :=
  ∀ (l : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F], 3 ≤ l → l % 2 = 1 →
    ∀ (N : DisjointReducedDivisorNormalForm l k F) (D : HDiv k F), N.M D 1 = D

def NormalFormCoprimeCoefficient : Prop :=
  ∀ (l : ℕ) (k F : Type) [Field k] [Field F] [Algebra k F], l.Prime → 3 ≤ l →
    ∀ (N : DisjointReducedDivisorNormalForm l k F) (D : HDiv k F), N.E 1 ≠ 0 → LNotPow l (N.sum + (l : ℤ) • D)

structure LIn (l : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
    [Algebra k' F'] (β : HPlace k F ≃ HPlace k' F') (S : F → F' → Prop) (BB : HDiv k F)
    (BB' : HDiv k' F') : Prop where
  nz : ∀ f f', S f f' → f ≠ 0 ∧ f' ≠ 0
  tot : ∀ f : F, f ≠ 0 → ∃ f', S f f'
  tot' : ∀ f' : F', f' ≠ 0 → ∃ f, S f f'
  mul : ∀ f f' g g', S f f' → S g g' → S (f * g) (f' * g')
  div : ∀ f f' (D : HDiv k F) (D' : HDiv k' F'), S f f' → IsDivOf k F f D → IsDivOf k' F' f' D' →
    ∃ N : HDiv k' F', D' = Finsupp.domCongr β D + (l : ℤ) • N
  ord : ∀ f f' (D : HDiv k F) (D' : HDiv k' F'), S f f' → IsDivOf k F f D → IsDivOf k' F' f' D' →
    LNotPow l D → (IsNewPartOrdinary l BB D ↔ IsNewPartOrdinary l BB' D')

end G
end PadicSections

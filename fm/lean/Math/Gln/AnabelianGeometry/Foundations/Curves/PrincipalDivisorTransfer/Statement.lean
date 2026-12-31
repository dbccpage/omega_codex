import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Statements

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def HasRiemannRochGenus (k E : Type) [Field k] [Field E] [Algebra k E] (g : ℤ) : Prop :=
  ∃ Kd : HDiv k E, ∀ D : HDiv k E, FiniteDimensional k (LSp D) ∧
    (Module.finrank k (LSp D) : ℤ) - Module.finrank k (LSp (Kd - D)) = D.deg + 1 - g

def IsPrimeDegreePair (l : ℕ) (A B : HDiv k F) (m : ℕ) : Prop :=
  (∀ V, A V = 0 ∨ A V = 1) ∧ (∀ V, B V = 0 ∨ B V = 1) ∧ (∀ V, A V = 0 ∨ B V = 0) ∧
    A.deg = m ∧ B.deg = m ∧ m.Prime ∧ m ≠ l

end

structure KummerCover (k F : Type) [Field k] [Field F] [Algebra k F] (n : ℕ) (h : F) : Type 1 where
  E : Type
  [fE : Field E]
  [aFE : Algebra F E]
  [akE : Algebra k E]
  [tow : IsScalarTower k F E]
  y : E
  pow : y ^ n = algebraMap F E h
  gen : IntermediateField.adjoin F ({y} : Set E) = ⊤
  ff : IsFunField k E

attribute [instance] KummerCover.fE KummerCover.aFE KummerCover.akE KummerCover.tow

noncomputable def FunctionFieldElementDegree (k E : Type) [Field k] [Field E] [Algebra k E] (z : E) : ℕ :=
  Module.finrank (IntermediateField.adjoin k ({z} : Set E)) E

def KummerGenusLowerBound : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
    IsFunField k F → (l : k) ≠ 0 → ∀ (j m : ℕ) (h : F) (A B : HDiv k F), IsPrimeDegreePair l A B m →
      IsDivOf k F h (A - B) → ∀ (C : KummerCover k F (l ^ j) h) (g : ℤ), HasRiemannRochGenus k C.E g →
        ((l : ℤ) ^ j - 1) * ((m : ℤ) - 1) ≤ g

def GenusUpperBoundTwoFunctions : Prop :=
  ∀ (k E : Type) [Field k] [IsAlgClosed k] [Field E] [Algebra k E], IsFunField k E →
    ∀ (m : ℕ) (z w : E) (g : ℤ), FunctionFieldElementDegree k E z = m → FunctionFieldElementDegree k E w = m →
      IntermediateField.adjoin k ({z, w} : Set E) = ⊤ → HasRiemannRochGenus k E g → g ≤ ((m : ℤ) - 1) ^ 2

def PrimeDegreeFunctionLemma : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
    IsFunField k F → (l : k) ≠ 0 → ∀ (j m : ℕ) (f : F) (A B N : HDiv k F), IsPrimeDegreePair l A B m →
      m < l ^ j → IsDivOf k F f (A - B + ((l : ℤ) ^ j) • N) →
      ∀ (C : KummerCover k F (l ^ j) f) (g : ℤ), HasRiemannRochGenus k C.E g → ((m : ℤ) - 1) ^ 2 < g →
        ∀ z : C.E, FunctionFieldElementDegree k C.E z = m → A - B ∈ Prin k F

def PrimeDegreesGenerate : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
    IsFunField k F → ∀ D : HDiv k F, IsReducedDivisor₂ D → D ∈ Prin k F →
      D ∈ AddSubgroup.closure {X | ∃ (A B : HDiv k F) (m : ℕ), IsPrimeDegreePair l A B m ∧ X = A - B ∧
        X ∈ Prin k F}

def DegreeEqPoleDegree : Prop :=
  ∀ (k E : Type) [Field k] [IsAlgClosed k] [Field E] [Algebra k E], IsFunField k E →
    ∀ (z : E) (Z P : HDiv k E) (m : ℕ), 0 ≤ Z → 0 ≤ P → (∀ V, Z V = 0 ∨ P V = 0) →
      P.deg = m → 1 ≤ m → IsDivOf k E z (Z - P) → FunctionFieldElementDegree k E z = m

structure PartnerKummerCovers (l : ℕ) (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
    [Algebra k' F'] (β : HPlace k F ≃ HPlace k' F') : Prop where
  kummerCover₂ : ∀ (h : F) (A B : HDiv k F) (m j : ℕ), IsPrimeDegreePair l A B m → IsDivOf k F h (A - B) →
    m < l ^ j → ∃ (C : KummerCover k F (l ^ j) h) (f' : F') (N' : HDiv k' F')
      (C' : KummerCover k' F' (l ^ j) f') (g : ℤ),
      IsDivOf k' F' f' (Finsupp.domCongr β A - Finsupp.domCongr β B + ((l : ℤ) ^ j) • N') ∧
      HasRiemannRochGenus k C.E g ∧ HasRiemannRochGenus k' C'.E g ∧ ∃ z : C'.E, FunctionFieldElementDegree k' C'.E z = m

end G
end PadicSections

import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Implications

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

noncomputable def NewFormsIndexPart {k F : Type u} [Field k] [Field F] [Algebra k F] {l : ℕ} {E : Type u} [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E] (c : CycCov (k := k) (F := F) l E)
    (J : Finset ℕ) : Submodule k (KaehlerDifferential k E) :=
  Submodule.span k {ω | ∃ j ∈ J, ∃ η, FormIn ((j : ℤ) • c.D) η ∧ ω = c.y ^ j • pull E η}

def FormPullbackInjCoprimeDeg (q : ℕ) : Prop :=
  ∀ (k F E : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E], q.Prime → IsFunField k F → IsFunField k E →
    ∀ l : ℕ, 0 < l → l.Coprime q → Module.finrank F E = l →
      Function.Injective (pull (k := k) (F := F) E)

def ExistsPrincipalDivisor (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F →
    ∀ f : F, f ≠ 0 → ∃ D : HDiv k F, IsDivOf k F f D

def CyclicCoverFormsIndepCoprime (q : ℕ) : Prop :=
  ∀ (k F E : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E], q.Prime → IsFunField k F → IsFunField k E →
    ∀ l : ℕ, 0 < l → l.Coprime q → ∀ c : CycCov (k := k) (F := F) l E,
      ∀ θ : ℕ → KaehlerDifferential k F,
        ∑ i ∈ Finset.range l, c.y ^ i • pull E (θ i) = 0 → ∀ i, i < l → θ i = 0

def NewFormPartDecomposition (q : ℕ) : Prop :=
  ∀ (k F E : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E], q.Prime → IsFunField k F → IsFunField k E →
    ∀ l : ℕ, ∀ c : CycCov (k := k) (F := F) l E, ∀ J : Finset ℕ, ∀ ω ∈ NewFormsIndexPart c J,
      ∃ η : ℕ → KaehlerDifferential k F, (∀ j : ℕ, FormIn ((j : ℤ) • c.D) (η j)) ∧
        ω = ∑ j ∈ J, c.y ^ j • pull E (η j)

def CartierKeepsNewFormPart (q : ℕ) : Prop :=
  ∀ (k F E : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F] [Field E]
    [Algebra k E] [Algebra F E] [IsScalarTower k F E], q.Prime → IsFunField k F → IsFunField k E →
    ∀ l : ℕ, 0 < l → l.Coprime q → ∀ c : CycCov (k := k) (F := F) l E, ∀ J : Finset ℕ,
      (∀ j ∈ J, 0 < j ∧ j < l) → (∀ j ∈ J, ∃ j' ∈ J, q * j' % l = j) →
      ∀ C : KaehlerDifferential k E →+ KaehlerDifferential k E, IsCartier q C →
        (∀ ω ∈ NewFormsIndexPart c J, C ω ∈ NewFormsIndexPart c J) ∧
        ((∀ CF : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q CF →
            ∀ j ∈ J, ∀ ω ∈ BoundedPoleForms k F ((q : ℤ) • ((j : ℤ) • c.D)), CF ω = 0 → ω = 0) →
          ∀ ω ∈ NewFormsIndexPart c J, C ω = 0 → ω = 0)

def DlogOfCartierFixed (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F →
    ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C →
      ∀ ω : KaehlerDifferential k F, C ω = ω → ∃ f : F, f ≠ 0 ∧ ω = dlog (k := k) f

def DivisorOfRegularDlog (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F →
    ∀ f : F, f ≠ 0 → dlog (k := k) f ∈ BoundedPoleForms k F 0 → ∃ D : HDiv k F, IsDivOf k F f (q • D)

def RegularDlogOfCartierFixed (q : ℕ) : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F], q.Prime → IsFunField k F →
    ∀ C : KaehlerDifferential k F →+ KaehlerDifferential k F, IsCartier q C →
      ∀ ω ∈ BoundedPoleForms k F 0, C ω = ω →
        ∃ (f : F) (D : HDiv k F), f ≠ 0 ∧ IsDivOf k F f (q • D) ∧ ω = dlog (k := k) f

def CyclicCoverFormsIndepCoprimeImplication (q : ℕ) : Prop :=
  OCaInPlace.{u} q → FormPullbackInjCoprimeDeg.{u} q → FormsSpannedByDUniformizer.{u} q → DUniformizerNeZero.{u} q → CyclicCoverFormsIndepCoprime.{u} q

def NewFormPartDecompositionUnconditional (q : ℕ) : Prop :=
  NewFormPartDecomposition.{u} q

def CartierKeepsNewFormPartImplication (q : ℕ) : Prop :=
  OCaInPlace.{u} q → CartierExistsOfUniformizer.{u} q → CartierMapsBoundedPoles.{u} q → CartierCommPullback.{u} q → CyclicCoverFormsIndepCoprime.{u} q → BoundedPoleFormsMul.{u} q → NewFormPartDecomposition.{u} q → BoundedPoleFormsSpanEq.{u} q → CartierKeepsNewFormPart.{u} q

def DlogOfCartierFixedImplication (q : ℕ) : Prop :=
  OCaInPlace.{u} q → FrobeniusUniformizerPowersSpan.{u} q → FrobeniusCoeffUnique.{u} q → FormsSpannedByDUniformizer.{u} q → DUniformizerNeZero.{u} q → CartierTopCoeffFormula.{u} q → DlogOfCartierFixed.{u} q

def DivisorOfRegularDlogImplication (q : ℕ) : Prop :=
  ValueZPowUniformizer.{u} q → ExistsPrincipalDivisor.{u} q → DerivIntegralOfIntegral.{u} q → DUniformizerNeZero.{u} q → ConstantValueOne.{u} q → BoundedPoleFormsSpanEq.{u} q →
    DivisorOfRegularDlog.{u} q

def RegularDlogOfCartierFixedImplication (q : ℕ) : Prop :=
  DlogOfCartierFixed.{u} q → DivisorOfRegularDlog.{u} q → RegularDlogOfCartierFixed.{u} q

def CartierNewFormsOfIndexPart (q : ℕ) : Prop :=
  CartierKeepsNewFormPart.{u} q → CartierInjectiveOnNewForms.{u} q

def FormPullbackInjPrimeOfCoprime (q : ℕ) : Prop :=
  FormPullbackInjCoprimeDeg.{u} q → FormPullbackInjPrimeDeg.{u} q

end Z
end PadicSections

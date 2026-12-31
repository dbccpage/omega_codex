import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel

open B

variable {k N : Type} [Field k] [Field N] [Algebra k N]

def divisorShiftAt (x : HPlace k N) (E : HDiv k N) : HDiv k N := E - E.deg • Finsupp.single x 1

def reducedTorsionDivisors (x : HPlace k N) (M : ℕ) : Set (HDiv k N) :=
  {E | 0 ≤ E ∧ LSp (E - Finsupp.single x 1) = ⊥ ∧ (M : ℤ) • divisorShiftAt x E ∈ Prin k N}

def torsionSupport (Cu : Set (HPlace k N)) (M : ℕ) : Set (HPlace k N) :=
  {V | V ∉ Cu ∧ ∃ x ∈ Cu, ∃ E ∈ reducedTorsionDivisors x M, E V ≠ 0}

def ReducedDivisorsPicTorsionBijection : Prop := ∀ (k N : Type) [Field k] [Field N] [Algebra k N], IsAlgClosed k → IsFunField k N →
  ∀ gN : ℕ, IsGenus k N (gN : ℤ) → ∀ (x : HPlace k N), x.deg = 1 → ∀ M : ℕ, 0 < M →
    (∀ c ∈ Pic0Tors k N M, ∃! E : HDiv k N, E ∈ reducedTorsionDivisors x M ∧
      ∃ h : divisorShiftAt x E ∈ DegreeZeroDivisors k N, (QuotientAddGroup.mk ⟨_, h⟩ : PicardZero k N) = c) ∧
    ∀ E ∈ reducedTorsionDivisors x M, E.deg ≤ gN

def TorsionSupportFiniteBound : Prop := ∀ (k N : Type) [Field k] [Field N] [Algebra k N], IsAlgClosed k → IsFunField k N →
  ∀ gN : ℕ, IsGenus k N (gN : ℤ) → ∀ (Cu : Set (HPlace k N)), Cu.Finite → (∀ x ∈ Cu, x.deg = 1) →
    ∀ M : ℕ, 0 < M → Finite (Pic0Tors k N M) →
    (torsionSupport Cu M).Finite ∧ (torsionSupport Cu M).ncard ≤ Cu.ncard * Nat.card (Pic0Tors k N M) * gN ∧
    ∀ s : ConstantPreservingAut₃ k N, (∀ x, x ∈ Cu ↔ HPlace.push s x ∈ Cu) → ∀ V, V ∈ torsionSupport Cu M ↔ HPlace.push s V ∈ torsionSupport Cu M

def carriesPlace₃ {N' : Type} [Field N'] [Algebra k N'] (th : N ≃+* N') (V : HPlace k N) (V' : HPlace k N') : Prop :=
  ∀ x : N, x ∈ V.1 ↔ th x ∈ V'.1

def TorsionSupportTransport : Prop := ∀ (k N N' : Type) [Field k] [Field N] [Algebra k N] [Field N'] [Algebra k N'],
  IsAlgClosed k → IsFunField k N → IsFunField k N' → ∀ (thK : k ≃+* k) (th : N ≃+* N'),
    (∀ c, th (algebraMap k N c) = algebraMap k N' (thK c)) →
    ∀ (Cu : Set (HPlace k N)) (Cu' : Set (HPlace k N')), (∀ V V', carriesPlace₃ th V V' → (V ∈ Cu ↔ V' ∈ Cu')) →
    ∀ M : ℕ, ∀ V V', carriesPlace₃ th V V' → (V ∈ torsionSupport Cu M ↔ V' ∈ torsionSupport Cu' M)

def PicTorsionCardLeChoose : Prop := ∀ (k N : Type) [Field k] [Field N] [Algebra k N], IsAlgClosed k → IsFunField k N →
  ∀ gN : ℕ, IsGenus k N (gN : ℤ) → ∀ (Cu : Set (HPlace k N)), Cu.Finite → Cu.Nonempty →
    (∀ x ∈ Cu, x.deg = 1) → ∀ M : ℕ, 0 < M → Finite (Pic0Tors k N M) → (torsionSupport Cu M).Finite →
    Nat.card (Pic0Tors k N M) ≤ Nat.choose ((torsionSupport Cu M).ncard + Cu.ncard + gN) gN

end MarkedCurveModel
end G
end PadicSections

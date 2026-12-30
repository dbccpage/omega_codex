import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TorsionSystems.DeckMatrix

open Matrix

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

def DivisorPushPow {k F : Type} [Field k] [Field F] [Algebra k F] (s : ConstantPreservingAut₃ k F) (i : ℕ) :
    AddMonoid.End (HDiv k F) :=
  (show AddMonoid.End (HDiv k F) from HDiv.push s) ^ i

def ApproximatesCharacterIndicator {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (D : PadicSections.Y.L0Data K F) (m : ℕ) (a : Fin D.C.l → ℤ) : Prop :=
  ∀ j : ZMod D.C.l, ‖D.C.io (∑ i, (a i : D.C.E) * D.C.ζl ^ ((i : ℕ) * j.val)) -
      (if j ∈ D.C.ResidueIndexSet then 1 else 0)‖ ≤ ‖(D.q : ℂ_[D.q])‖ ^ m

def GroupRingActionOnDivisors {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (D : PadicSections.Y.L0Data K F) (a : Fin D.C.l → ℤ) : AddMonoid.End (HDiv D.kq D.C.Fb) :=
  ∑ i, a i • DivisorPushPow D.σq (i : ℕ)

def InIsotypicPart {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (D : PadicSections.Y.L0Data K F) (m : ℕ) (x : HDiv D.kq D.C.Fb) : Prop :=
  x ∈ DegreeZeroDivisors D.kq D.C.Fb ∧ ((D.q : ℤ) ^ m) • x ∈ Prin D.kq D.C.Fb ∧
    ∀ a, ApproximatesCharacterIndicator D m a → GroupRingActionOnDivisors D a x - x ∈ Prin D.kq D.C.Fb

def ExistsIdempotentApprox : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∀ m : ℕ, ∃ a : Fin D.C.l → ℤ, ApproximatesCharacterIndicator D m a

def DivisibleOfCharacterValuesSmall : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∀ (m : ℕ) (c : Fin D.C.l → ℤ),
      (∀ j : ZMod D.C.l, ‖D.C.io (∑ i, (c i : D.C.E) * D.C.ζl ^ ((i : ℕ) * j.val))‖ ≤
        ‖(D.q : ℂ_[D.q])‖ ^ m) → ∀ i, ((D.q : ℤ) ^ m) ∣ c i

def ReducedDeckPowEqId : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∀ x : HDiv D.kq D.C.Fb, DivisorPushPow D.σq D.C.l x = x

def ReducedPicZeroDivisibleByResidueChar : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∀ x ∈ DegreeZeroDivisors D.kq D.C.Fb, ∃ y ∈ DegreeZeroDivisors D.kq D.C.Fb,
      (D.q : ℤ) • y - x ∈ Prin D.kq D.C.Fb

def IsotypicPartLevelOneBasis : Prop :=
  ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (D : PadicSections.Y.L0Data K F),
    FormsFrameHypotheses D → ∃ D1 : Fin D.C.h → HDiv D.kq D.C.Fb, (∀ i, InIsotypicPart D 1 (D1 i)) ∧
      (∀ n : Fin D.C.h → ℤ, ∑ i, n i • D1 i ∈ Prin D.kq D.C.Fb → ∀ i, (D.q : ℤ) ∣ n i) ∧
      ∀ x, InIsotypicPart D 1 x → ∃ n : Fin D.C.h → ℤ, x - ∑ i, n i • D1 i ∈ Prin D.kq D.C.Fb

end K
end PadicSections

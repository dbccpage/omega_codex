import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DicksonQuotientCurve.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

def QuadraticCoverPushPull : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (C Y : Type) [Field C] [Field Y] [Algebra k C]
    [Algebra k Y] [Algebra C Y] [IsScalarTower k C Y], IsFunField k C → IsFunField k Y →
    Module.finrank C Y = 2 → ∀ τ : Y ≃ₐ[C] Y, τ ≠ 1 → ∀ n : ℕ,
  ∃ (pu : Pic0Tors k Y n →+ Pic0Tors k C n) (pl : Pic0Tors k C n →+ Pic0Tors k Y n),
    (∀ x, pl (pu x) = x + Pic0Tors.push placeDegreeAutInvariant_holds.{0}
      (ConstAutOfAlgEquiv (τ.restrictScalars k)) n x) ∧
    ∀ (sC : ConstantPreservingAut₃ k C) (sY : ConstantPreservingAut₃ k Y),
      (∀ c : C, sY.σ (algebraMap C Y c) = algebraMap C Y (sC.σ c)) →
      ∀ x, pl (Pic0Tors.push placeDegreeAutInvariant_holds.{0} sC n x) =
        Pic0Tors.push placeDegreeAutInvariant_holds.{0} sY n (pl x)

end G
end PadicSections

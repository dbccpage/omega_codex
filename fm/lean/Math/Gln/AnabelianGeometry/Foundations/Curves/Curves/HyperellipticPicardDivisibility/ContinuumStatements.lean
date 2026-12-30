import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Hyperelliptic.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace K

def HyperellipticPicZeroDivisible : Prop := ∀ (Om F : Type) [Field Om] [IsAlgClosed Om] [CharZero Om] [Field F]
  [Algebra Om F] (f : Om[X]) (g : ℕ) (_C : KCurve Om F f), Cardinal.mk Om ≤ Cardinal.continuum →
  KSmooth f g → (∀ i, IsAlgebraic ℚ (f.coeff i)) →
  ∀ n : ℕ, 1 ≤ n → ∀ a : PadicSections.B.PicardZero Om F, ∃ b, n • b = a

def TorsionAtAlgebraicPointsSmall : Prop := ∀ (Om F : Type) [Field Om] [IsAlgClosed Om] [CharZero Om] [Field F]
  [Algebra Om F] (f : Om[X]) (g : ℕ) (C : KCurve Om F f), Cardinal.mk Om ≤ Cardinal.continuum →
  KSmooth f g → (∀ i, IsAlgebraic ℚ (f.coeff i)) →
  ∀ n : ℕ, 1 ≤ n → ∀ a : PadicSections.B.PicardZero Om F, n • a = 0 → ∃ D : PadicSections.B.DegreeZeroDivisors Om F,
    (QuotientAddGroup.mk D : PadicSections.B.PicardZero Om F) = a ∧ ∀ V ∈ (D : PadicSections.B.HDiv Om F).support,
      (∃ x y : Om, IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y ∧ C.IsFirstChartPoint V x y) ∨
        (∃ w : Om, IsAlgebraic ℚ w ∧ C.IsSecondChartPoint g V 0 w)

end K
end PadicSections

end

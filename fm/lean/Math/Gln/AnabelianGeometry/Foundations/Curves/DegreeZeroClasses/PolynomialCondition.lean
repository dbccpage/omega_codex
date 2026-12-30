import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.Openness
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoints.Admissibility

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

theorem movingPointsDivisor_const_eq_zsmul {k F K₁ : Type} [Field k] [Field F] [Algebra k F] [Field K₁] [Algebra k K₁]
    {N : ℕ} (zP : Fin N → HPlace k K₁ → HPlace k F) (m : ℕ) (P : HPlace k K₁) :
    MovingPointsDivisor zP (fun _ => m) P = (m : ℤ) • MovingPointsDivisor zP (fun _ => 1) P := by
  unfold MovingPointsDivisor
  rw [Finset.smul_sum]
  simp

theorem SaOOpH_ident {k F : Type} [Field k] [Field F] [Algebra k F] (D₀ J X B : HDiv k F)
    (n e m q : ℕ) (hq : (q : ℤ) = (n : ℤ) * e + m) :
    (q : ℤ) • (D₀ + J) + (e : ℤ) • (X + (B - (n : ℤ) • D₀) - (n : ℤ) • J) - ((e + 1 : ℕ) : ℤ) • B =
      ((m : ℤ) • D₀ - B) + (e : ℤ) • X - ((e + 1 : ℕ) : ℤ) • (0 : HDiv k F) + (m : ℤ) • J := by
  rw [hq]
  push_cast
  module

def MovingPointsPolynomialCondition : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F], p.Prime → p ≠ 2 → PadicSections.G.PicHyp k F → IsFunField k F →
  ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ → MovingExactFormLocus k F p K₁

end G
end PadicSections
end

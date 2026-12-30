import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

namespace PadicSections
namespace K

open AbsoluteGrothendieck.ClassGroupPTorsion PadicSections.B

theorem degHom_eq_abstractDivisorDegree (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) : degHom k F = AbstractDivisorDegree (HPlace k F) := by
  refine AddMonoidHom.ext fun D => ?_
  change HDiv.deg D = dg D
  unfold HDiv.deg dg
  refine Finsupp.sum_congr fun V _ => ?_
  rw [PadicSections.V.CPDeg1_main k F hF V]
  simp

theorem div0_eq_ker_abstractDivisorDegree (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (hF : IsFunField k F) : DegreeZeroDivisors k F = (AbstractDivisorDegree (HPlace k F)).ker := by
  unfold DegreeZeroDivisors
  rw [degHom_eq_abstractDivisorDegree k F hF]

theorem picZeroIsoAbstractPicZero_holds : PicZeroIsoAbstractPicZero := by
  intro k F _ _ _ _ hF
  unfold PicardZero AbstractPicZero
  rw [div0_eq_ker_abstractDivisorDegree k F hF]
  exact ⟨AddEquiv.refl _⟩

end K
end PadicSections

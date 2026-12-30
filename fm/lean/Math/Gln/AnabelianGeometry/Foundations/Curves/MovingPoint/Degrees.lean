import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Degrees02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorNormalForm.BasePoints
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

theorem deg_eq_zero_of_mem_prin₂ {k F : Type} [Field k] [Field F] [Algebra k F] {p l n : ℕ}
    (hs : SaVStd k F p l n) (D : HDiv k F) (hD : D ∈ Prin k F) : D.deg = 0 := by
  have : IsAlgClosed k := hs.1
  exact PadicSections.V.principal_degree_zero_of_riemannRoch PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_algClosed k F hs.2.2.2.2.2.1 D hD

theorem SaVGlueDeg_sum {k F : Type} [Field k] [Field F] [Algebra k F] {p l n : ℕ}
    (hs : SaVStd k F p l n) (s : Multiset (HPlace k F)) :
    HDiv.deg ((s.map fun w => Finsupp.single w (1 : ℤ)).sum : HDiv k F) = Multiset.card s := by
  have : IsAlgClosed k := hs.1
  induction s using Multiset.induction_on with
  | empty => simp [HDiv.deg]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    change degHom k F (_ + _) = _
    rw [map_add]
    change HDiv.deg _ + HDiv.deg _ = _
    rw [ih, divisor_deg_single₂ hs.2.2.2.2.2.1]
    simp
    ring

theorem SaVGlueDeg_sub {k F : Type} [Field k] [Field F] [Algebra k F] (D E : HDiv k F) :
    HDiv.deg (D - E) = HDiv.deg D - HDiv.deg E := by
  change degHom k F (D - E) = degHom k F D - degHom k F E
  exact map_sub _ _ _

end G
end PadicSections

end

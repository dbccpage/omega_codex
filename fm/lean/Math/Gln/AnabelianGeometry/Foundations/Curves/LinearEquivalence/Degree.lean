import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

namespace PadicSections
namespace G

open B

theorem nonzeroFunctionHasDivisor_holds : NonzeroFunctionHasDivisor := by
  intro k F _ _ _ _ hF f hf
  exact (PadicSections.V.CBaseT_base k F hF).2.2.1 f hf

theorem principalDivisorDegreeZeroAlgClosed_holds : PrincipalDivisorDegreeZeroAlgClosed := by
  intro k F _ _ _ _ hF D hD
  exact PadicSections.K.deg_principal_eq_zero k F hF D hD

theorem placeBijectionPreservesDegree_holds : PlaceBijectionPreservesDegree := by
  intro k F k' F' _ _ _ _ _ _ _ _ hF hF' β X
  have h1 := (PadicSections.V.CBaseT_base k F hF).2.2.2.2.2.1
  have h2 := (PadicSections.V.CBaseT_base k' F' hF').2.2.2.2.2.1
  unfold HDiv.deg
  simp only [h1, h2, Nat.cast_one, mul_one]
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

end G
end PadicSections

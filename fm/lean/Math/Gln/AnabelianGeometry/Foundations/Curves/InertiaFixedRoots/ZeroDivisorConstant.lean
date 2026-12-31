import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.DescentLemmas

noncomputable section

namespace PadicSections
namespace G

open HE

theorem constOfNoZerosNoPoles_holds : ConstOfNoZerosNoPoles := by
  intro p ka K _ _ _ _ _ L hL hC
  letI := SubfieldInclusionAlgebra hL
  obtain ⟨-, -, -, -, hac, hF⟩ := hC
  haveI : IsAlgClosed (ClosureConstantField (K := K) p) := hac
  have hB := PadicSections.V.CBaseT_base (ClosureConstantField (K := K) p) L hF
  intro f _ hf0
  obtain ⟨c, hc⟩ := PadicSections.V.exists_eq_const_of_isDivOf_zero hB.2.2.2.1 hf0
  exact ⟨c, by rw [hc]; rfl⟩

end G
end PadicSections

end

import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.KummerStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.Representation
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero

noncomputable section

namespace PadicSections
namespace G

open HE

theorem functionHasUniqueDivisorDegZero_holds : FunctionHasUniqueDivisorDegZero := by
  intro p ka K _ _ _ _ _ L hL hC
  letI := SubfieldInclusionAlgebra hL
  obtain ⟨-, -, -, -, hac, hF⟩ := hC
  haveI : IsAlgClosed (ClosureConstantField (K := K) p) := hac
  have hB := PadicSections.V.CBaseT_base (ClosureConstantField (K := K) p) L hF
  refine ⟨fun f hf => ?_, fun f D D' _ hD hD' => PadicSections.V.isDivOf_unique_of_uniformizers₂ hB.2.1 hD hD'⟩
  obtain ⟨D, hD⟩ := hB.2.2.1 f hf
  refine ⟨D, hD, ?_⟩
  have h0 := PadicSections.K.deg_principal_eq_zero (ClosureConstantField (K := K) p) L hF D ⟨f, hf, hD⟩
  exact AddMonoidHom.mem_ker.2 h0

end G
end PadicSections

end

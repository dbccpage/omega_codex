import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceOneClass.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.PairsEqualDegree

noncomputable section

namespace PadicSections
namespace G

theorem c3DegEq_holds : C3DegEq := by
  intro p l _ K _ _ D e1 t m b g x hgx a hg
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  exact GeneratorPairDegreeEq.gen D e1 t _ _ hgx a hg

end G
end PadicSections

end

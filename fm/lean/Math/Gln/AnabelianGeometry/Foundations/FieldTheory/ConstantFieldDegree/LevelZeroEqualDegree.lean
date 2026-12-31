import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldDegree.PairsEqualDegree

noncomputable section

namespace PadicSections
namespace G

theorem partnersSameDegree_holds : PartnersSameDegree := by
  intro p l _ _ _ ka K _ _ _ _ _ _ D _ _ _ _ m t _ _ e1 _ g x hgx a hg
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  exact GeneratorPairDegreeEq.gen D e1 t _ _ hgx a hg

end G
end PadicSections

end

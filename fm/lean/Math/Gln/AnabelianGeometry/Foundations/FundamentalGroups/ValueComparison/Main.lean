import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ValueComparison.CommonEllPart
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleCharacters.FirstClause

noncomputable section

namespace PadicSections
namespace G

theorem unitValuesOfCompatibleCharacters_holds : UnitValuesOfCompatibleCharacters := by
  intro hK3 hL1 p l _ hl hpl F K' _ _ _ _ _ hK th a hin h h0 hfix hunit
  have hA := GeometricImageFixesRoots.geometric_image_fixes_roots hK3 hL1 hl hpl hK hin h0 hfix hunit
  exact ⟨hA, ValuesSamePrimePart.common_ell_part_at_inertial_pairs (F := F) hl hpl hin h0 hunit hA⟩

theorem unitValuesAtInertialPairs_of_nontrivialImage (h1 : InertialPairOfNontrivialImage) : UnitValuesAtInertialPairs :=
  unitValuesAtInertialPairs_of_inertialPair unitValuesOfCompatibleCharacters_holds equivariantCharSystemTrivial_holds h1

end G
end PadicSections

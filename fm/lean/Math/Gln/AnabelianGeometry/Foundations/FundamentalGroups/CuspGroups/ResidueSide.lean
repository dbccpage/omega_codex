import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.ClassDefs
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.DependentFormBasic

noncomputable section

namespace PadicSections
namespace G

open B

theorem residueFieldAlgClosedCharP_holds : ResidueFieldAlgClosedCharP := by
  intro p k₁ _ _ _ hp O _
  refine ⟨GrdNineADropBasic_res_algClosed O, ?_⟩
  rw [CharP.charP_iff_prime_eq_zero hp]
  have h2 : (p : O) = 0 := by
    apply Subtype.ext
    simp
  rw [← map_natCast (IsLocalRing.residue O), h2, map_zero]

end G
end PadicSections

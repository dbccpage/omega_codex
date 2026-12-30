import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InducedCharacter.SumStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G

theorem exists_openNormal_le_of_isOpen {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (O : Subgroup G) (hO : IsOpen (O : Set G)) :
    ∃ M : Subgroup G, IsOpenNormalSubgroup M ∧ M ≤ O := by
  let O' : OpenSubgroup G := ⟨O, hO⟩
  have : Finite (G ⧸ O) := Subgroup.quotient_finite_of_isOpen O hO
  have : Subgroup.FiniteIndex O := Subgroup.finiteIndex_of_finite_quotient
  have hcl : IsClosed (O : Set G) := OpenSubgroup.isClosed O'
  refine ⟨O.normalCore, ⟨Subgroup.isOpen_of_isClosed_of_finiteIndex _ (O.normalCore_isClosed hcl),
    Subgroup.normalCore_normal O⟩, Subgroup.normalCore_le O⟩

end G
end PadicSections

end

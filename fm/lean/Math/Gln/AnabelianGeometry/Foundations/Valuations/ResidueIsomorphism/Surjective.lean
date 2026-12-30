import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueIsomorphism.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

theorem openNormalCore_holds : OpenNormalCore := by
  intro k L A _ _ _ _ _ l S X hX
  have : CompactSpace (towerGaloisGroup₂ k L A l S) := (compact_totallyDisconnected_towerGroup k L A l S).1
  have hC : IsClosed (X : Set (towerGaloisGroup₂ k L A l S)) := Subgroup.isClosed_of_isOpen X hX
  obtain ⟨H, hH⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one
    (G := towerGaloisGroup₂ k L A l S) (W := (X : Set (towerGaloisGroup₂ k L A l S))) ⟨hC, hX⟩ X.one_mem
  exact ⟨H.toSubgroup, H.isOpen', H.isNormal', fun x hx => hH hx⟩

end G
end PadicSections

end

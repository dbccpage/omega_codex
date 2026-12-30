import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem ptTwBigA_base {S : Set (HPlace k L)} (hT : twTowHyp k L A l S) : twBase k L A l :=
  ⟨hT.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1⟩

theorem ptTwBigA_core {S : Set (HPlace k L)} (hT : twTowHyp k L A l S)
    (H H₀ : Subgroup (towerGaloisGroup₂ k L A l S)) (hH : IsOpen (H : Set (towerGaloisGroup₂ k L A l S)))
    (hH₀ : IsOpen (H₀ : Set (towerGaloisGroup₂ k L A l S))) :
    ∃ N : Subgroup (towerGaloisGroup₂ k L A l S), N ≤ H ∧ N ≤ H₀ ∧ N.Normal ∧ IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) := by
  obtain ⟨-, hc, htd, -⟩ := galois_towerGroup_isProL k L A l S (ptTwBigA_base hT)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hH.inter hH₀) ⟨H.one_mem, H₀.one_mem⟩
  exact ⟨N.toSubgroup, fun x hx => (hN hx).1, fun x hx => (hN hx).2, N.isNormal', N.isOpen'⟩

end G
end PadicSections

end

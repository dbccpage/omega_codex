import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.RankGenusFormula
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.BaseLayer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumAxioms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement

noncomputable section

namespace PadicSections
namespace G

open B

theorem finite_continuous_chars_tower_group (hK : TowerKummerTheory) {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] {l : ℕ} {S : Set (HPlace k L)} (hT : twTowHyp k L A l S) :
    Finite (CgChar l (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))) := by
  obtain ⟨hk, hCI, hF, hA, halg, hl, hl0, hHS⟩ := hT
  haveI := hk
  have hB : twBase k L A l := ⟨hk, hF, hA, halg, hl, hl0⟩
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ l hl hl0
  obtain ⟨gL, hgL⟩ := PadicSections.K.exists_isGenus_of_isFunField k L hF
  obtain ⟨hF1, hfin, -, hg⟩ := topLayer_genus_and_places (A := A) (l := l) S hk hF hHS.1
  letI := layerConstantAlgebra (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))
  have hc := rank_eq_two_mul_genus_add_card_sub_one hK hB z hz ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ) hCI
    hfin gL hF1 (hg gL hgL)
  unfold CgD at hc
  exact Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hl.ne_zero)

end G
end PadicSections

end

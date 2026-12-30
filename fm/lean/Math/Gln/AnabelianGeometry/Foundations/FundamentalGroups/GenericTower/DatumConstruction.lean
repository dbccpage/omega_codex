import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.DatumStatements

noncomputable section

namespace PadicSections
namespace G

open B

theorem twDatumC_of (hG : GaloisTowerGroupIsProL) (hF : TowerGroupTopologicallyFG) (hC : CanonicalGeneratorExistsUnique) (hE : TowerQuotientByInertia)
    (hFr : TwFrC) (hR : TwResC) (hN : DatumNormProperty) (hK : TowerDatumRankCondition) : TwDatumC := by
  intro k L A _ _ _ _ _ l S x hT hx z hz W hW r Wc hWc1 hWc2
  have hB : twBase k L A l :=
    ⟨hT.1, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, hT.2.2.2.2.2.2.1⟩
  obtain ⟨-, hc, ht, hp⟩ := hG k L A l (insert x S) hB
  have hf := hF k L A l S x hT hx
  obtain ⟨⟨de, hde, -⟩, hgen⟩ := hC k L A l (insert x S) hB z hz W
  choose c hc' using fun i => (hC k L A l (insert x S) hB z hz (Wc i)).1.exists
  have hyp : twDatHyp l S x z W r Wc de c := ⟨hT, hx, hz, hW, hWc1, hWc2, hde, hc'⟩
  obtain ⟨hJ, eb, heb⟩ := hE k L A l S x z W r Wc de c hc ht hp hf hyp
  refine ⟨twSdDat l (insert x S) hc ht hp hf r de c, ContinuousMulEquiv.refl _, rfl, eb,
    fun g y y' h => heb g y y' h, hde, fun i => hc' i, hgen de hde,
    fun i => (hC k L A l (insert x S) hB z hz (Wc i)).2 (c i) (hc' i), ?_,
    hFr k L A l S x z W r Wc de c hc ht hp hf hyp, hR k L A l S x z W r Wc de c hc ht hp hf hyp,
    hN k L A l S x z W r Wc de c hc ht hp hf hyp, hK k L A l S x z W r Wc de c hc ht hp hf hyp⟩
  rw [← hJ]
  ext g
  simp only [Subgroup.mem_map]
  exact ⟨fun ⟨y, hy, he⟩ => he ▸ hy, fun h => ⟨g, h, rfl⟩⟩

end G
end PadicSections

end

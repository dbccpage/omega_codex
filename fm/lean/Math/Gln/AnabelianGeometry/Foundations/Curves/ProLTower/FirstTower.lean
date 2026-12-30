import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.FixingFunctionField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace SourceTowerAdmissibility

open TowerGroupFixesBase

theorem sourceTowerAdmissible_of (hC : TowerActionCriterion) (hL : ConstantAutomorphismLift) : SourceTowerAdmissible := by
  intro p l _ _ K _ _ k _ _ _ F F' _ _ _ _ F₀ F₀' A A' _ _ _ _ hlp hK hb hKf d hd φ
  refine hC p l K k F A hlp hK hb (PiG k A l F₀) d (PiG k A l F₀).subtype hd ?_ ?_ ?_
  · intro g hg x
    refine fix_F hKf (g : RingAut (TT k A F l)) (fun c => ?_) ((mem_fixingGroup_iff _).1 g.2) x
    have := hd g c
    rw [hg] at this
    exact this
  · refine ⟨∅, fun σ hσ _ => ?_⟩
    have hm : σ ∈ PiG k A l F₀ := (mem_fixingGroup_iff σ).2 (fun x _ => hσ x)
    refine ⟨⟨σ, hm⟩, ?_, rfl⟩
    ext c
    exact cT_injective l ((hd ⟨σ, hm⟩ c).symm.trans (hσ _))
  · intro J
    obtain ⟨K₁, hK₁, h⟩ := hL p l K k F F₀ A hlp hK hb hKf J
    refine ⟨K₁, hK₁, fun σ hσ => ?_⟩
    obtain ⟨g, hg1, hg2⟩ := h σ hσ
    refine ⟨g, ?_, hg2⟩
    ext c
    exact cT_injective l ((hd g c).symm.trans (hg1 c))

end SourceTowerAdmissibility

end PadicSections.G.Mv

import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.FixingFunctionField

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace TargetTowerAdmissibility

open TowerGroupFixesBase

theorem sourceTowerAdmissible'_of (hC : TowerActionCriterion) (hL : ConstantAutomorphismLift) : TargetTowerAdmissible := by
  intro p l _ _ K _ _ k _ _ _ F F' _ _ _ _ F₀ F₀' A A' _ _ _ _ hlp hK hb hb' hKf hKf' d hd φ hov hop
  refine hC p l K k F' A' hlp hK hb' (PiG k A l F₀) d ((PiG k A' l F₀').subtype.comp φ)
    (fun g c => hov.1 g c (d g c) (hd g c)) ?_ ?_ ?_
  · intro g hg x
    refine fix_F hKf' (φ g : RingAut (TT k A' F' l)) (fun c => ?_) ((mem_fixingGroup_iff _).1 (φ g).2) x
    exact hov.1 g c c (by rw [hd g c, hg]; rfl)
  · obtain ⟨J, hJ⟩ := hop
    refine ⟨J, fun σ hσ hJσ => ?_⟩
    obtain ⟨g, hgF, hφ⟩ := hJ ⟨σ, (mem_fixingGroup_iff σ).2 fun x _ => hσ x⟩ hσ hJσ
    refine ⟨g, ?_, congrArg Subtype.val hφ⟩
    ext c
    exact cT_injective l ((hd g c).symm.trans (hgF _))
  · intro J'
    choose Jy hJy using hov.2
    obtain ⟨K₁, hK₁, h⟩ := hL p l K k F F₀ A hlp hK hb hKf (J'.biUnion Jy)
    refine ⟨K₁, hK₁, fun σ hσ => ?_⟩
    obtain ⟨g, hg1, hg2⟩ := h σ hσ
    refine ⟨g, ?_, fun y hy => hJy y g (fun x hx => hg2 x (Finset.mem_biUnion.2 ⟨y, hy, hx⟩))⟩
    ext c
    exact cT_injective l ((hd g c).symm.trans (hg1 c))

end TargetTowerAdmissibility

end PadicSections.G.Mv

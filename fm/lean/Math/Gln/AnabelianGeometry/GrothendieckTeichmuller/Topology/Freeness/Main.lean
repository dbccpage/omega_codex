import Mathlib
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.Freeness.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open PadicSections.GrothendieckTeichmullerTheory.T PadicSections.GrothendieckTeichmullerTheory.K

private theorem hat_map_cls_eq_of_discretePathClass (b : PuncturedLine a01) (γ : Path b b) :
    Hat.map (fw a01) (cls γ) = Hat.of (fw a01 (discretePathClass γ)) := by
  rw [Hat.map, cls, Hat.lift_of, MonoidHom.comp_apply]

theorem freenessStatement_holds : freenessStatement₂ := by
  intro hP hV
  refine ⟨⟨_, _, _, standard_loopAroundZero_loopAroundOne⟩, fun b γ δ hs => ?_⟩
  have hg : Hat.map (fw a01) (cls γ) = fx := by rw [hat_map_cls_eq_of_discretePathClass, freeWord_standard_loop_zero hV b γ δ hs]; rfl
  have hd : Hat.map (fw a01) (cls δ) = fy := by rw [hat_map_cls_eq_of_discretePathClass, freeWord_standard_loop_eq_of_one hV b γ δ hs]; rfl
  have hl : ∀ w, Hat.map (fw a01) (ev (cls γ) (cls δ) w) = w := fun w => by
    rw [ev_map, hg, hd, ev_id]
  have hm : ∀ w, ev (cls γ) (cls δ) w ∈ P b b := fun w =>
    mem_Pi.mp (ev_mem (ProfiniteFundamentalGroup b) (Subgroup.isClosed_topologicalClosure _)
      (mem_Pi.mpr (cls_mem γ)) (mem_Pi.mpr (cls_mem δ)) w)
  refine ⟨fun w _ => hm w, fun w _ w' _ h => by rw [← hl w, ← hl w', h], fun g hg' => ?_⟩
  exact ⟨Hat.map (fw a01) g, trivial, (hP (Fin 2) a01 b b).injOn (hm _) hg' (hl _)⟩

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

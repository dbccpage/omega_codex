import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

namespace PadicSections.GrothendieckTeichmullerTheory.T

theorem covering_fourth_lemma_of_premise (hFgOn : FgOn) :
    Up := by
  intro I J _ j a b
  refine P.ind ((P.compact a b).image (profinitePathMap (fg j)).continuous).isClosed fun p => ?_
  obtain ⟨_, ⟨q, rfl⟩, h⟩ := (hFgOn I J j).2 a b ⟨p, rfl⟩
  refine ⟨cls q, cls_mem q, ?_⟩
  change profinitePathMap (fg j) (cls q) = cls p
  rw [profinitePathMap, cls, Hat.lift_of, MonoidHom.comp_apply, h, cls]

end PadicSections.GrothendieckTeichmullerTheory.T

import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part27
import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.GaloisAction.Part29

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem pV4 : V4 := by
  intro τ
  refine ⟨fun S S' t ht => ⟨exists_conjugate_mem_OL τ S S' t ht, fun f' hf' => ?_⟩,
    fun I t ht => ⟨exists_conjugate_mem_OM τ I t ht, fun f' hf' => ?_⟩, exists_equiv_mk_of_ringEquiv τ⟩
  · obtain ⟨f, hf, e⟩ := exists_conjugate_mem_OL τ.symm S' S t.symm (fun w => by
      have h1 := ht (t.symm w)
      rw [Equiv.apply_symm_apply] at h1
      rw [h1, RingEquiv.symm_apply_apply]) f' hf'
    refine ⟨f, hf, fun x => ?_⟩
    have h2 := e (t x)
    rw [Equiv.symm_apply_apply] at h2
    rw [h2, RingEquiv.apply_symm_apply]
  · obtain ⟨f, hf, e⟩ := exists_conjugate_mem_OM τ.symm I t.symm (fun a a' h =>
      t.symm_apply_eq.mpr (ht a' a (fun i => by rw [h i, RingEquiv.apply_symm_apply])).symm) f' hf'
    refine ⟨f, hf, fun x => ?_⟩
    have h2 := e (t x)
    rw [Equiv.symm_apply_apply] at h2
    rw [h2, RingEquiv.apply_symm_apply]

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

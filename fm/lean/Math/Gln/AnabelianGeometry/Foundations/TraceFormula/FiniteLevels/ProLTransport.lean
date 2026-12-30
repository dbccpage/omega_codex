import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Defs

namespace PadicSections
namespace G
namespace FreeProLTransport

variable {l : ℕ} {G G' : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']

theorem proL_of_continuousMulEquiv₂ (e : G ≃ₜ* G') (h : CgProL l G) : CgProL l G' := by
  intro N hN hO
  obtain ⟨a, ha⟩ := h (N.comap e.toMulEquiv.toMonoidHom) (hN.comap _)
    (hO.preimage e.continuous)
  refine ⟨a, ?_⟩
  rw [← ha, Subgroup.index_comap_of_surjective _ e.toMulEquiv.surjective]

theorem freeOn_transp (e : G ≃ₜ* G') {d : ℕ} {x : Fin d → G} (h : CgFreeOn l x) :
    CgFreeOn l (fun i => e (x i)) := by
  obtain ⟨hd, hf⟩ := h
  refine ⟨?_, ?_⟩
  · have hmap : ((Subgroup.closure (Set.range (fun i => e (x i)))) : Set G') =
        e '' ((Subgroup.closure (Set.range x) : Subgroup G) : Set G) := by
      have : Set.range (fun i => e (x i)) = (e.toMulEquiv.toMonoidHom) '' Set.range x := by
        rw [← Set.range_comp]; rfl
      rw [this, ← MonoidHom.map_closure]
      rfl
    rw [hmap]
    exact e.toHomeomorph.surjective.denseRange.dense_image e.continuous hd
  · intro P _ _ hP f
    obtain ⟨φ, hφo, hφ⟩ := hf P hP f
    refine ⟨φ.comp e.symm.toMulEquiv.toMonoidHom, ?_, ?_⟩
    · have : ((φ.comp e.symm.toMulEquiv.toMonoidHom).ker : Set G') =
          e.symm ⁻¹' (φ.ker : Set G) := rfl
      rw [this]
      exact hφo.preimage e.symm.continuous
    · intro i
      show φ (e.symm (e (x i))) = f i
      rw [e.symm_apply_apply]
      exact hφ i

end FreeProLTransport
end G
end PadicSections

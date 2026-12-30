import Mathlib

namespace PadicSections
namespace G

open Module LinearMap Submodule

theorem trace_eq_trace_restrict_add_trace_mapQ₂ {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (W : Submodule k V) (f : V →ₗ[k] V) (h : W ≤ W.comap f) :
    LinearMap.trace k V f = LinearMap.trace k W (f.restrict h) +
      LinearMap.trace k (V ⧸ W) (W.mapQ W f h) := by
  obtain ⟨C, hC⟩ := W.exists_isCompl
  have e1 : f = f ∘ₗ (W.subtype ∘ₗ W.projectionOnto C hC) +
      f ∘ₗ (C.subtype ∘ₗ C.projectionOnto W hC.symm) := by
    rw [← comp_add]
    have := projection_add_projection_eq_id hC
    simp only [projection] at this
    rw [this, comp_id]
  rw [show trace k V f = _ from congrArg (trace k V) e1, map_add]
  congr 1
  · rw [← comp_assoc, trace_comp_comm']
    congr 1
    ext x
    have hx : f x ∈ W := h x.2
    simp [projectionOnto_apply_of_mem_left hC hx]
  · rw [← comp_assoc, trace_comp_comm',
      ← trace_conj' (W.mapQ W f h) (quotientEquivOfIsCompl W C hC)]
    congr 1

end G
end PadicSections

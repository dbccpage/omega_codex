import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.ConstantsEmbeddingPowers

noncomputable section

namespace PadicSections
namespace G
namespace ClosedKernelStableSubset

open scoped Topology

variable {K : Type} [Field K]

theorem t2Space_absoluteGaloisGroup : T2Space (HE.GK K) := krullTopology_t2

theorem all_of_dense {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] (π : E →* HE.GK K) (hπ : Continuous π) (H : Set E) (hcl : IsClosed H)
    (hF : ∀ e ∈ H, ∀ f ∈ π.ker, e * f ∈ H)
    (hden : ∀ (g : HE.GK K) (N : Subgroup (HE.GK K)), IsOpen (N : Set (HE.GK K)) → N.Normal →
      ∃ h ∈ π '' H, g⁻¹ * h ∈ N) (e : E) : e ∈ H := by
  have := t2Space_absoluteGaloisGroup (K := K)
  have hIc : IsClosed (π '' H) := (hcl.isCompact.image hπ).isClosed
  have hmem : π e ∈ π '' H := by
    rw [← hIc.closure_eq, mem_closure_iff_nhds]
    intro U hU
    set g := π e
    have h1 : {x : HE.GK K | g * x ∈ U} ∈ 𝓝 (1 : HE.GK K) := by
      have hc : Continuous fun x : HE.GK K => g * x := continuous_const.mul continuous_id
      have := hc.continuousAt (x := 1) (by simpa using hU)
      exact this
    obtain ⟨E', hfd, hE'⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) _).mp h1
    have := hfd
    obtain ⟨N, hN, hNo, hNn⟩ := exists_open_normal_le_of_isOpen₃ E'.fixingSubgroup E'.fixingSubgroup_isOpen
    obtain ⟨h, hh, hgh⟩ := hden g N hNo hNn
    refine ⟨h, ?_, hh⟩
    have := hE' (hN hgh)
    simpa using this
  obtain ⟨h', hh', he⟩ := hmem
  have hk : h'⁻¹ * e ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  have := hF h' hh' _ hk
  simpa using this

end ClosedKernelStableSubset
end G
end PadicSections

end

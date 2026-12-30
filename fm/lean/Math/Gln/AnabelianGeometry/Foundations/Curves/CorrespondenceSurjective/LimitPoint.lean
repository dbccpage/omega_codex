import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceSurjective.OpenNormalSubgroups

noncomputable section

namespace PadicSections
namespace G
namespace CompactFactorLimitPoint

open HE Topology

variable {K : Type} [Field K]

theorem lim_one {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (A : Set (GK K × Y)) (g : GK K)
    (h : ∀ N : Subgroup (GK K), IsOpen (N : Set (GK K)) → N.Normal → ∃ q ∈ A, g⁻¹ * q.1 ∈ N) :
    ∃ x : Y, (g, x) ∈ closure A := by
  let J := {N : Subgroup (GK K) // IsOpen (N : Set (GK K)) ∧ N.Normal}
  have hJ : Nonempty J := ⟨⟨⊤, isOpen_univ, inferInstance⟩⟩
  let t : J → Set Y := fun N => closure (Prod.snd '' {q | q ∈ A ∧ g⁻¹ * q.1 ∈ N.1})
  have htd : Directed (· ⊇ ·) t := by
    intro N1 N2
    refine ⟨⟨N1.1 ⊓ N2.1, N1.2.1.inter N2.2.1, by haveI := N1.2.2; haveI := N2.2.2; exact Subgroup.normal_inf_normal _ _⟩, ?_, ?_⟩
    · apply closure_mono
      rintro _ ⟨q, ⟨hq, hq1⟩, rfl⟩
      exact ⟨q, ⟨hq, (Subgroup.mem_inf.mp hq1).1⟩, rfl⟩
    · apply closure_mono
      rintro _ ⟨q, ⟨hq, hq1⟩, rfl⟩
      exact ⟨q, ⟨hq, (Subgroup.mem_inf.mp hq1).2⟩, rfl⟩
  have htn : ∀ N, (t N).Nonempty := by
    intro N
    obtain ⟨q, hq, hq1⟩ := h N.1 N.2.1 N.2.2
    exact ⟨q.2, subset_closure ⟨q, ⟨hq, hq1⟩, rfl⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn
    (fun N => isClosed_closure.isCompact) (fun N => isClosed_closure)
  refine ⟨x, ?_⟩
  rw [mem_closure_iff_nhds]
  intro T hT
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hT
  obtain ⟨U, hU, V, hV, hUV⟩ := hT
  have hU1 : (fun k => g * k) ⁻¹' U ∈ 𝓝 (1 : GK K) := by
    apply (continuous_const_mul g).continuousAt.preimage_mem_nhds
    simpa using hU
  obtain ⟨N, hNo, hNn, hNU, -⟩ := GaloisOpenNormalSubgroups.nhds_normal _ hU1 (⊥ : IntermediateField K (Cl K))
  have hxN := Set.mem_iInter.mp hx ⟨N, hNo, hNn⟩
  rw [mem_closure_iff_nhds] at hxN
  obtain ⟨_, hyV, ⟨q, ⟨hqA, hq1⟩, rfl⟩⟩ := hxN V hV
  refine ⟨q, hUV ⟨?_, hyV⟩, hqA⟩
  have := hNU hq1
  simpa using this

theorem lim_all {Y ι : Type} [TopologicalSpace Y] [CompactSpace Y] (A : ι → Set (GK K × Y))
    (P : ι → Prop) (hne : ∃ i, P i)
    (hdir : ∀ i j, P i → P j → ∃ k, P k ∧ A k ⊆ A i ∧ A k ⊆ A j) (g : GK K)
    (h : ∀ i, P i → ∀ N : Subgroup (GK K), IsOpen (N : Set (GK K)) → N.Normal →
      ∃ q ∈ A i, g⁻¹ * q.1 ∈ N) :
    ∃ x : Y, ∀ i, P i → (g, x) ∈ closure (A i) := by
  let J := {i // P i}
  obtain ⟨i0, hi0⟩ := hne
  have hJ : Nonempty J := ⟨⟨i0, hi0⟩⟩
  let t : J → Set Y := fun i => (fun y : Y => ((g, y) : GK K × Y)) ⁻¹' closure (A i.1)
  have hcl : ∀ i, IsClosed (t i) := fun i =>
    isClosed_closure.preimage (Continuous.prodMk_right g)
  have htd : Directed (· ⊇ ·) t := by
    intro i j
    obtain ⟨k, hk, hki, hkj⟩ := hdir i.1 j.1 i.2 j.2
    exact ⟨⟨k, hk⟩, fun y hy => closure_mono hki hy, fun y hy => closure_mono hkj hy⟩
  have htn : ∀ i, (t i).Nonempty := fun i => lim_one (A i.1) g (h i.1 i.2)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t htd htn
    (fun i => (hcl i).isCompact) hcl
  exact ⟨x, fun i hi => Set.mem_iInter.mp hx ⟨i, hi⟩⟩

end CompactFactorLimitPoint
end G
end PadicSections

end

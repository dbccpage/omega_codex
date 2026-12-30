import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

theorem hopfianInAmbient_of_hopfian (hh : HopfianCofinalOpenSubgroups) (he : ProfiniteExtensionStatement) (hc : ProfiniteClosureFacts) : HopfianInAmbient := by
  intro P _ _ _ S hS
  have hD : IsClosed ((cl S : Subgroup P) : Set P) := Subgroup.isClosed_topologicalClosure _
  have hA : Subgroup.closure S ≤ cl S := Subgroup.le_topologicalClosure _
  have hSD : S ⊆ (cl S : Subgroup P) := fun s hs => hA (Subgroup.subset_closure hs)
  constructor
  · intro f hf
    have : CompactSpace (cl S) := isCompact_iff_compactSpace.mp hD.isCompact
    let ι : (cl S) →ₜ* P := ⟨(cl S).subtype, continuous_subtype_val⟩
    have hι : Function.Injective ι := Subtype.val_injective
    have him : ι '' (ι ⁻¹' S) = S :=
      Set.image_preimage_eq_of_subset fun s hs => ⟨⟨s, hSD hs⟩, rfl⟩
    have htop : cl (ι ⁻¹' S) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have h1 := (hc (cl S) P).1 ι (ι ⁻¹' S)
      rw [him] at h1
      have h2 : ι x ∈ ((cl S : Subgroup P) : Set P) := x.2
      rw [← h1] at h2
      obtain ⟨y, hy, e⟩ := h2
      exact hι e ▸ hy
    have hm : ∀ x : cl S, f x ∈ cl S := fun x => hf.subset ⟨x, x.2, rfl⟩
    let g : (cl S) →ₜ* (cl S) :=
      ⟨(f.toMonoidHom.comp (cl S).subtype).codRestrict (cl S) hm,
        (f.continuous.comp continuous_subtype_val).subtype_mk hm⟩
    have hg : Function.Surjective g := by
      intro y
      obtain ⟨x, hx, e⟩ := hf.symm.subset y.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩
    have hi := (hh (cl S) (ι ⁻¹' S) (hS.preimage hι.injOn) htop).2 g hg
    intro x hx y hy e
    exact congrArg Subtype.val (hi (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext e))
  · intro U hU
    obtain ⟨hUc, hUi⟩ := (hc P P).2.2.2.2.2.1 U (cl S) hD hU
    obtain ⟨hUD, N, hN⟩ := hU
    have : Group.FG (Subgroup.closure S) :=
      (Group.fg_iff_subgroup_fg _).mpr ((Subgroup.fg_iff _).mpr ⟨S, rfl, hS⟩)
    have : (U.subgroupOf (Subgroup.closure S)).FiniteIndex :=
      ⟨fun h => hUi (Subgroup.relIndex_eq_zero_of_le_right hA h)⟩
    obtain ⟨T, hT, hTf⟩ := (Subgroup.fg_iff _).mp ((Group.fg_iff_subgroup_fg _).mp
      (Subgroup.fg_of_index_ne_zero (U.subgroupOf (Subgroup.closure S))))
    refine ⟨(Subgroup.closure S).subtype '' T, hTf.image _, ?_⟩
    unfold cl
    rw [← MonoidHom.map_closure, hT, Subgroup.subgroupOf_map_subtype]
    refine le_antisymm ?_ (Subgroup.topologicalClosure_minimal _ inf_le_left hUc)
    intro u hu
    have huD : u ∈ closure (Subgroup.closure S : Set P) := hUD hu
    show u ∈ closure ((U ⊓ Subgroup.closure S : Subgroup P) : Set P)
    rw [mem_closure_iff] at huD ⊢
    intro o ho huo
    have hop : IsOpen ((fun x => u⁻¹ * x) ⁻¹' (N.toSubgroup : Set P)) :=
      N.isOpen'.preimage (continuous_const.mul continuous_id)
    obtain ⟨a, ⟨hao, haN⟩, haA⟩ := huD _ (ho.inter hop)
      ⟨huo, by show u⁻¹ * u ∈ N.toSubgroup; rw [inv_mul_cancel]; exact one_mem _⟩
    refine ⟨a, hao, ?_, haA⟩
    have h1 : u⁻¹ * a ∈ U := hN ⟨(cl S).mul_mem ((cl S).inv_mem (hUD hu)) (hA haA), haN⟩
    have h2 := mul_mem hu h1
    rwa [mul_inv_cancel_left] at h2

end P1
end PadicSections.GrothendieckTeichmullerTheory

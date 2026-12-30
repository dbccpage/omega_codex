import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

theorem p1_inj (he : ProfiniteExtensionStatement) (hc : ProfiniteClosureFacts) (ho : FiniteIndexOpenSubgroups) : CompletionInjectivityTest := by
  intro G P _ _ _ _ f
  constructor
  · intro hinj H _ hH
    obtain ⟨hop, hcm, -, -⟩ := (ho G).1 H hH
    set U : Subgroup (Hat G) := cl (Hat.of '' (H : Set G)) with hU
    have hcl : IsClosed (Hat.lift f '' (U : Set (Hat G))ᶜ) :=
      (hop.isClosed_compl.isCompact.image (map_continuous (Hat.lift f))).isClosed
    have h1 : (1 : P) ∉ closure (Hat.lift f '' (U : Set (Hat G))ᶜ) := by
      rw [hcl.closure_eq]
      rintro ⟨x, hx, hx1⟩
      have : x = 1 := hinj (hx1.trans (map_one (Hat.lift f)).symm)
      exact hx (this ▸ U.one_mem)
    rw [(hc P P).2.2.2.1] at h1
    obtain ⟨N, hN⟩ := not_forall.1 h1
    refine ⟨N, fun g hg => ?_⟩
    by_contra hgH
    refine hN ⟨f g, ⟨Hat.of g, fun h => hgH ?_, Hat.lift_of f g⟩, ?_⟩
    · rw [← hcm]; exact h
    · rw [mul_one]; exact N.toSubgroup.inv_mem hg
  · intro h
    refine (injective_iff_map_eq_one (Hat.lift f)).2 fun x hx => ?_
    have hx1 : x ∈ closure ({1} : Set (Hat G)) := by
      rw [(hc (Hat G) (Hat G)).2.2.2.1]
      intro U
      refine ⟨1, rfl, ?_⟩
      rw [inv_one, one_mul]
      by_contra hxU
      obtain ⟨N, hN⟩ := h (U.toSubgroup.comap Hat.of) (U.isNormal'.comap _)
        ((ho G).2 U.toSubgroup U.isOpen').1
      have hW : IsOpen ((U.toSubgroup : Set (Hat G))ᶜ ∩ Hat.lift f ⁻¹' (N.toSubgroup : Set P)) :=
        (U.toSubgroup.isClosed_of_isOpen U.isOpen').isOpen_compl.inter
          (N.isOpen'.preimage (map_continuous (Hat.lift f)))
      obtain ⟨g, hg1, hg2⟩ := (Hat.dense (G := G)).exists_mem_open hW
        ⟨x, hxU, by rw [Set.mem_preimage, hx]; exact N.toSubgroup.one_mem⟩
      rw [Set.mem_preimage, Hat.lift_of] at hg2
      exact hg1 (hN hg2)
    rwa [closure_singleton] at hx1

end P1
end PadicSections.GrothendieckTeichmullerTheory

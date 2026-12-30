import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ClosedRelations.CompactIntersection

namespace PadicSections
namespace G

theorem exists_map_approx_hom_mod_open_normal {G' G : Type} [Group G'] [TopologicalSpace G'] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (D : ProfiniteCorrespondenceDatum G' G)
    (U : Subgroup G → Subgroup G')
    (h5 : ∀ (N₁ : Subgroup G) [N₁.Normal], IsOpen (N₁ : Set G) → ∃ th ∈ FiniteLevelHoms D N₁,
      ∀ N : Subgroup G, IsOpenNormalSubgroup N → N₁ ≤ N → ∀ g ∈ U N,
        ∃ y ∈ N, th g = (QuotientGroup.mk y : G ⧸ N₁)) :
    ∃ f : G' → G, ∀ i : {N : Subgroup G // IsOpenNormalSubgroup N},
      (∀ g h, (f (g * h))⁻¹ * (f g * f h) ∈ i.1) ∧
      (∀ g, ∃ x, (g, x) ∈ D.CC ∧ ∃ k : ℤ, x⁻¹ * f g ^ k ∈ i.1) ∧
      (∀ g ∈ U i.1, f g ∈ i.1) := by
  let I := {N : Subgroup G // IsOpenNormalSubgroup N}
  let Aset : I → G' → Set G := fun i g =>
    {y | ∃ x, (g, x) ∈ D.CC ∧ ∃ k : ℤ, x⁻¹ * y ^ k ∈ i.1}
  let C : I → Set (G' → G) := fun i =>
    ((⋂ g : G', ⋂ h : G', {f : G' → G | (f (g * h))⁻¹ * (f g * f h) ∈ (i.1 : Set G)}) ∩
    (⋂ g : G', {f : G' → G | f g ∈ Aset i g})) ∩
    (⋂ N : I, ⋂ (_ : i.1 ≤ N.1), ⋂ g : G', ⋂ (_ : g ∈ U N.1),
      {f : G' → G | f g ∈ (N.1 : Set G)})
  have ev : ∀ g : G', Continuous fun f : G' → G => f g := fun g => continuous_apply g
  have hNcl : ∀ N : I, IsClosed (N.1 : Set G) := fun N => N.1.isClosed_of_isOpen N.2.1
  have hA : ∀ i g, IsClosed (Aset i g) := by
    intro i g
    refine isClosed_of_saturated_isOpen_subgroup i.1 i.2.1 _ ?_
    intro a z haz hz
    obtain ⟨x, hx, k, hk⟩ := hz
    have := i.2.2
    refine ⟨x, hx, k, QuotientGroup.eq.mp ?_⟩
    have e : (QuotientGroup.mk a : G ⧸ i.1) = QuotientGroup.mk z := QuotientGroup.eq.mpr haz
    have e2 : (QuotientGroup.mk x : G ⧸ i.1) = QuotientGroup.mk (z ^ k) :=
      QuotientGroup.eq.mpr hk
    rw [e2, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow, e]
  have hcl : ∀ i : I, IsClosed (C i) := by
    intro i
    refine ((isClosed_iInter fun g => isClosed_iInter fun h => ?_).inter
      (isClosed_iInter fun g => ?_)).inter (isClosed_iInter fun N => isClosed_iInter fun _ =>
        isClosed_iInter fun g => isClosed_iInter fun _ => ?_)
    · exact (hNcl i).preimage ((ev (g * h)).inv.mul ((ev g).mul (ev h)))
    · exact (hA i g).preimage (ev g)
    · exact (hNcl N).preimage (ev g)
  have mono : ∀ i j : I, i.1 ≤ j.1 → C i ⊆ C j := by
    intro i j hij f hfC
    simp only [C, Aset, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hfC ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hfC
    refine ⟨⟨fun g h => hij (h1 g h), fun g => ?_⟩, fun N hN g hg => h3 N (hij.trans hN) g hg⟩
    obtain ⟨x, hx, k, hk⟩ := h2 g
    exact ⟨x, hx, k, hij hk⟩
  have hne : ∀ i : I, (C i).Nonempty := by
    intro i
    have := i.2.2
    obtain ⟨th, hS, hU'⟩ := h5 i.1 i.2.1
    choose f hf using fun g => QuotientGroup.mk_surjective (th g)
    refine ⟨f, ?_⟩
    simp only [C, Aset, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨⟨fun g h => ?_, fun g => ?_⟩, fun N hN g hg => ?_⟩
    · refine QuotientGroup.eq.mp ?_
      rw [QuotientGroup.mk_mul, hf, hf, hf, map_mul]
    · obtain ⟨x, hx, hz⟩ := hS g
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hz
      refine ⟨x, hx, k, QuotientGroup.eq.mp ?_⟩
      rw [QuotientGroup.mk_zpow, hf, hk]
    · obtain ⟨y, hy, hty⟩ := hU' N.1 N.2 hN g hg
      have e : (f g)⁻¹ * y ∈ i.1 := QuotientGroup.eq.mp (by rw [hf, hty])
      have e2 : f g = y * ((f g)⁻¹ * y)⁻¹ := by group
      rw [e2]
      exact N.1.mul_mem hy (N.1.inv_mem (hN e))
  obtain ⟨f, hf⟩ := exists_mem_iInter_of_openNormal C mono hne hcl
  refine ⟨f, fun i => ?_⟩
  have hfi := hf i
  simp only [C, Aset, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hfi
  exact ⟨hfi.1.1, hfi.1.2, fun g hg => hfi.2 i le_rfl g hg⟩

end G
end PadicSections

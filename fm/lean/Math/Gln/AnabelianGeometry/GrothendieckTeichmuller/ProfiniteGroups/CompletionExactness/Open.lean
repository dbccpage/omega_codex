import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

private theorem open_subgroup_comap_finiteIndex (G : Type) [Group G] (U : Subgroup (Hat G))
    (hU : IsOpen (U : Set (Hat G))) :
    (U.comap Hat.of).FiniteIndex ∧ U = cl (Hat.of '' (U.comap Hat.of : Set G)) := by
  constructor
  · haveI : Finite (Hat G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
    haveI : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    refine ⟨?_⟩
    rw [Subgroup.index_comap]
    exact Subgroup.FiniteIndex.index_ne_zero
  · apply le_antisymm
    · intro x hx
      have h := (Hat.dense (G := G)).subset_closure_image_preimage_of_isOpen hU hx
      exact closure_mono Subgroup.subset_closure h
    · apply Subgroup.topologicalClosure_minimal _ _ (Subgroup.isClosed_of_isOpen U hU)
      rw [Subgroup.closure_le]
      rintro _ ⟨g, hg, rfl⟩
      exact hg

private theorem exists_open_subgroup_comap_eq₂ (G : Type) [Group G] (H : Subgroup G) [H.FiniteIndex] :
    ∃ U : Subgroup (Hat G), IsOpen (U : Set (Hat G)) ∧ U.comap Hat.of = H ∧
      U.index = H.index ∧ (H.Normal → U.Normal) := by
  letI : TopologicalSpace (G ⧸ H.normalCore) := ⊥
  haveI : DiscreteTopology (G ⧸ H.normalCore) := ⟨rfl⟩
  haveI : IsTopologicalGroup (G ⧸ H.normalCore) := {}
  let p := QuotientGroup.mk' H.normalCore
  have hp : Function.Surjective p := QuotientGroup.mk'_surjective _
  let q := Hat.lift p
  have hq : q.toMonoidHom.comp Hat.of = p := MonoidHom.ext fun g => Hat.lift_of p g
  have hs : Function.Surjective q.toMonoidHom := fun y => by
    obtain ⟨g, rfl⟩ := hp y
    exact ⟨Hat.of g, Hat.lift_of p g⟩
  have hH : (H.map p).comap p = H := by
    apply Subgroup.comap_map_eq_self
    rw [QuotientGroup.ker_mk']
    exact H.normalCore_le
  refine ⟨(H.map p).comap q.toMonoidHom, ?_, ?_, ?_, ?_⟩
  · exact (isOpen_discrete (H.map p : Set (G ⧸ H.normalCore))).preimage q.continuous
  · rw [Subgroup.comap_comap, hq, hH]
  · rw [Subgroup.index_comap_of_surjective _ hs, ← Subgroup.index_comap_of_surjective _ hp, hH]
  · intro hn
    exact (hn.map p hp).comap _

theorem OPN_holds : FiniteIndexOpenSubgroups := by
  intro G _
  refine ⟨fun H hH => ?_, open_subgroup_comap_finiteIndex G⟩
  obtain ⟨U, h1, h2, h3, h4⟩ := exists_open_subgroup_comap_eq₂ G H
  have h := (open_subgroup_comap_finiteIndex G U h1).2
  rw [h2] at h
  rw [← h]
  exact ⟨h1, h2, h3, h4⟩

end P1
end PadicSections.GrothendieckTeichmullerTheory

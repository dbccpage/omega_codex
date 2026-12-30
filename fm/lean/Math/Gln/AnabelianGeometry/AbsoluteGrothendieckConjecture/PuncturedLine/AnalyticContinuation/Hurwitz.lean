import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement

namespace AbsoluteGrothendieck.PuncturedLineGroup.AnalyticMonodromy
noncomputable section

theorem closure_insert_congr₂ {G : Type} [Group G] (a : G) {S T : Set G} (h : Subgroup.closure S = Subgroup.closure T) :
    Subgroup.closure (insert a S) = Subgroup.closure (insert a T) := by
  have key : ∀ {S T : Set G}, Subgroup.closure S = Subgroup.closure T →
      Subgroup.closure (insert a S) ≤ Subgroup.closure (insert a T) := by
    intro S T h
    rw [Subgroup.closure_le]
    intro z hz
    rcases hz with rfl | hz
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · have : z ∈ Subgroup.closure T := h ▸ Subgroup.subset_closure hz
      exact Subgroup.closure_mono (Set.subset_insert _ _) this
  exact le_antisymm (key h) (key h.symm)

theorem hurwitz_reorder_prod_closure {ι G : Type} [Group G] {l l' : List ι} (hp : l.Perm l') :
    l.Nodup → ∀ g : ι → G, ∃ g' : ι → G, (∀ i : ι, IsConj (g i) (g' i)) ∧ (∀ i : ι, i ∉ l → g' i = g i) ∧
      (l'.map g').prod = (l.map g).prod ∧
      Subgroup.closure (g' '' {i : ι | i ∈ l}) = Subgroup.closure (g '' {i : ι | i ∈ l}) := by
  classical
  induction hp with
  | nil => intro _ g; exact ⟨g, fun i => IsConj.refl _, fun _ _ => rfl, rfl, rfl⟩
  | @cons x l1 l2 hp ih =>
    intro hn g
    rw [List.nodup_cons] at hn
    obtain ⟨g1, hc, ho, hpr, hcl⟩ := ih hn.2 g
    refine ⟨g1, hc, fun i hi => ho i (fun h => hi (List.mem_cons_of_mem _ h)), ?_, ?_⟩
    · simp only [List.map_cons, List.prod_cons, hpr, ho x hn.1]
    · have hs : {i : ι | i ∈ x :: l1} = insert x {i : ι | i ∈ l1} := by
        ext i; simp
      rw [hs, Set.image_insert_eq, Set.image_insert_eq, ho x hn.1]
      exact closure_insert_congr₂ _ hcl
  | swap x y l =>
    intro hn g
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    obtain ⟨⟨hyx, hyl⟩, hxl, _⟩ := hn
    refine ⟨Function.update g x (g y * g x * (g y)⁻¹), ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = x
      · subst hi; rw [Function.update_self]; exact isConj_iff.mpr ⟨g y, rfl⟩
      · rw [Function.update_of_ne hi]
    · intro i hi
      have : i ≠ x := fun h => hi (by simp [h])
      exact Function.update_of_ne this _ _
    · have hl : l.map (Function.update g x (g y * g x * (g y)⁻¹)) = l.map g := by
        apply List.map_congr_left
        intro i hi
        exact Function.update_of_ne (fun (h : i = x) => hxl (by rw [← h]; exact hi)) _ _
      simp only [List.map_cons, List.prod_cons, hl, Function.update_self,
        Function.update_of_ne hyx]
      group
    · have hs : {i : ι | i ∈ y :: x :: l} = insert y (insert x {i : ι | i ∈ l}) := by
        ext i; simp
      have hl : Function.update g x (g y * g x * (g y)⁻¹) '' {i : ι | i ∈ l} = g '' {i : ι | i ∈ l} := by
        apply Set.image_congr
        intro i hi
        exact Function.update_of_ne (fun (h : i = x) => hxl (by rw [← h]; exact hi)) _ _
      rw [hs, Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, hl,
        Function.update_self, Function.update_of_ne hyx]
      apply le_antisymm
      · rw [Subgroup.closure_le]
        intro z hz
        simp only [Set.mem_insert_iff] at hz
        rcases hz with rfl | rfl | hz
        · exact Subgroup.subset_closure (by simp)
        · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
            (Subgroup.subset_closure (by simp))) (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
        · exact Subgroup.subset_closure (by simp [hz])
      · rw [Subgroup.closure_le]
        intro z hz
        simp only [Set.mem_insert_iff] at hz
        rcases hz with rfl | rfl | hz
        · exact Subgroup.subset_closure (by simp)
        · have e : (g y)⁻¹ * (g y * g x * (g y)⁻¹) * g y = g x := by group
          suffices q : ((g y)⁻¹ * (g y * g x * (g y)⁻¹) * g y ∈ Subgroup.closure
            (insert (g y) (insert (g y * g x * (g y)⁻¹) (g '' {i : ι | i ∈ l})))) by rwa [e] at q
          exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
            (Subgroup.subset_closure (by simp))) (Subgroup.subset_closure (by simp))
        · exact Subgroup.subset_closure (by simp [hz])
  | @trans l1 l2 l3 h1 h2 ih1 ih2 =>
    intro hn g
    obtain ⟨g1, hc1, ho1, hp1, hl1⟩ := ih1 hn g
    obtain ⟨g2, hc2, ho2, hp2, hl2⟩ := ih2 (h1.nodup_iff.mp hn) g1
    have hs : {i : ι | i ∈ l1} = {i : ι | i ∈ l2} := Set.ext fun i => h1.mem_iff
    refine ⟨g2, fun i => (hc1 i).trans (hc2 i), fun i hi => ?_, hp2.trans hp1, ?_⟩
    · rw [ho2 i (fun h => hi (h1.mem_iff.mpr h)), ho1 i hi]
    · rw [← hs] at hl2; exact hl2.trans hl1

theorem hurwitz_moves : Hur_Cut := by
  intro ι G _ l l' g hn hp
  obtain ⟨g', hc, _, hpr, hcl⟩ := hurwitz_reorder_prod_closure hp hn g
  exact ⟨g', hc, hpr, hcl⟩

end
end AbsoluteGrothendieck.PuncturedLineGroup.AnalyticMonodromy

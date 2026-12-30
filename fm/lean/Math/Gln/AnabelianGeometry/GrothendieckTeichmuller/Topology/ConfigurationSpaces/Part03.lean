import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

namespace PadicSections.GrothendieckTeichmullerTheory.T
open Set

section
variable {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace W]

theorem umap_ucls_eq (f : C(X, Y)) {x y : X} (p : Path x y) :
    umap f (discretePathClass p) = discretePathClass (p.map f.continuous) := by
  rw [umap, PathGroupoidUniversalGroup.lift_apply_ucls]

theorem discretePathMap_mem (f : C(X, Y)) {x y : X} {g : PathGroupoidUniversalGroup X} (h : g ∈ DiscretePathClasses x y) :
    umap f g ∈ DiscretePathClasses (f x) (f y) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨_, (umap_ucls_eq f p).symm⟩

theorem discretePathMap_comp (g : C(Y, Z)) (f : C(X, Y)) (p : PathGroupoidUniversalGroup X) :
    umap (g.comp f) p = umap g (umap f p) := by
  have a : umap (g.comp f) = (umap g).comp (umap f) :=
    PresentedGroup.ext (rels := pRel X) fun a => by
      change umap _ (discretePathClass a.2.2) = umap g (umap f (discretePathClass a.2.2))
      rw [umap_ucls_eq, umap_ucls_eq, umap_ucls_eq]; rfl
  exact DFunLike.congr_fun a p

theorem discretePathMap_id (p : PathGroupoidUniversalGroup X) : umap (ContinuousMap.id X) p = p := by
  have b : umap (ContinuousMap.id X) = MonoidHom.id _ :=
    PresentedGroup.ext (rels := pRel X) fun a => by
      change umap _ (discretePathClass a.2.2) = discretePathClass a.2.2
      rw [umap_ucls_eq]; rfl
  exact DFunLike.congr_fun b p

theorem exists_inverse_of_isHomeomorph (h : C(Y, W)) (hh : IsHomeomorph h) :
    ∃ k : C(W, Y), k.comp h = ContinuousMap.id Y ∧ h.comp k = ContinuousMap.id W := by
  obtain ⟨-, k, k1, k2, kc⟩ := isHomeomorph_iff_exists_inverse.1 hh
  exact ⟨⟨k, kc⟩, ContinuousMap.ext k1, ContinuousMap.ext k2⟩

theorem bijOn_discretePathMap_comp_ker (i : C(X, Y)) (h : C(Y, W)) (hh : IsHomeomorph h) (p : C(Y, Z)) (q : C(W, Z))
    (e : q.comp h = p) (u v : X)
    (b : BijOn (umap i) (DiscretePathClasses u v) {g ∈ DiscretePathClasses (i u) (i v) | umap p g = 1}) :
    BijOn (umap (h.comp i)) (DiscretePathClasses u v) {g ∈ DiscretePathClasses (h (i u)) (h (i v)) | umap q g = 1} := by
  obtain ⟨k, k1, k2⟩ := exists_inverse_of_isHomeomorph h hh
  have l1 : ∀ g, umap k (umap h g) = g := fun g => by rw [← discretePathMap_comp, k1, discretePathMap_id]
  have l2 : ∀ g, umap h (umap k g) = g := fun g => by rw [← discretePathMap_comp, k2, discretePathMap_id]
  have k3 : ∀ y, k (h y) = y := fun y => DFunLike.congr_fun k1 y
  refine ⟨fun g hg => ⟨discretePathMap_mem (h.comp i) hg, ?_⟩, fun g hg g' hg' t => b.injOn hg hg' ?_, fun g hg => ?_⟩
  · rw [discretePathMap_comp, ← discretePathMap_comp q, e]; exact (b.mapsTo hg).2
  · rw [discretePathMap_comp, discretePathMap_comp] at t
    rw [← l1 (umap i g), t, l1]
  · have m := discretePathMap_mem k hg.1
    rw [k3, k3] at m
    obtain ⟨c, hc, t⟩ := b.surjOn ⟨m, by rw [← e, discretePathMap_comp, l2]; exact hg.2⟩
    exact ⟨c, hc, by rw [discretePathMap_comp, t, l2]⟩

theorem bijOn_profinitePathMap_comp_ker (i : C(X, Y)) (h : C(Y, W)) (hh : IsHomeomorph h) (p : C(Y, Z)) (q : C(W, Z))
    (e : q.comp h = p) (u v : X)
    (b : BijOn (profinitePathMap i) (P u v) {g ∈ P (i u) (i v) | profinitePathMap p g = 1}) :
    BijOn (profinitePathMap (h.comp i)) (P u v) {g ∈ P (h (i u)) (h (i v)) | profinitePathMap q g = 1} := by
  obtain ⟨k, k1, k2⟩ := exists_inverse_of_isHomeomorph h hh
  have l1 : ∀ g, profinitePathMap k (profinitePathMap h g) = g := fun g => by rw [← profinitePathMap_comp, k1, gmap_id_apply]
  have l2 : ∀ g, profinitePathMap h (profinitePathMap k g) = g := fun g => by rw [← profinitePathMap_comp, k2, gmap_id_apply]
  have k3 : ∀ y, k (h y) = y := fun y => DFunLike.congr_fun k1 y
  refine ⟨fun g hg => ⟨P.map (h.comp i) hg, ?_⟩, fun g hg g' hg' t => b.injOn hg hg' ?_, fun g hg => ?_⟩
  · rw [profinitePathMap_comp, ← profinitePathMap_comp q, e]; exact (b.mapsTo hg).2
  · rw [profinitePathMap_comp, profinitePathMap_comp] at t
    rw [← l1 (profinitePathMap i g), t, l1]
  · have m := P.map k hg.1
    rw [k3, k3] at m
    obtain ⟨c, hc, t⟩ := b.surjOn ⟨m, by rw [← e, profinitePathMap_comp, l2]; exact hg.2⟩
    exact ⟨c, hc, by rw [profinitePathMap_comp, t, l2]⟩
end

theorem exists_section_puncturedLineFamily_homeomorph (slc_holds : ConfigurationSlice) (I : Type) [Nontrivial I] (a : PlaneConfiguration I) :
    ∃ (s : C(M I, PlaneConfiguration I)) (x : M I), s x = a ∧ IsHomeomorph (PuncturedLineFamily.up s) ∧
      (fg (sm I)).comp (PuncturedLineFamily.up s) = PuncturedLineFamily.pr s := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  obtain ⟨s, h1, h2, h3⟩ := slc_holds I i j (a.1 i) (a.1 j) hij (a.2.ne hij)
  refine ⟨s, mk a, h3.injective ?_, h2, ContinuousMap.ext fun w => (h1 w.1.1).1⟩
  obtain ⟨e1, e2, e3⟩ := h1 (mk a)
  simp only [e1, e2, e3]

end PadicSections.GrothendieckTeichmullerTheory.T

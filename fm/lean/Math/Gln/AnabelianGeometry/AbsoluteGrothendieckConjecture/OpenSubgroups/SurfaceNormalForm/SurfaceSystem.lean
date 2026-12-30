import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.NormalFormStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceNormalForm.NormalFormInduction

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceNormalForm
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP

section
variable (p : ℕ) [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]

def isSurfacePairList (U : Subgroup F) (l : List (U × U)) : Prop :=
  commutatorListProd₂ l = 1 ∧ ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ m : List (P × P),
    m.length = l.length → commutatorListProd₂ m = 1 →
    ∃! t : U →* P, IsLocallyConstant t ∧ l.map (Prod.map t t) = m

lemma isSurfacePairList_move (U : Subgroup F) (M : pairListMove) (l : List (U × U)) (h : isSurfacePairList p U l) :
    isSurfacePairList p U (M.f l) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by rw [M.rf]; exact h1, fun P _ _ hP m hm hr => ?_⟩
  have hl : (M.g m).length = l.length := by
    have e := M.lf (M.g m)
    rw [M.fg] at e
    rw [← e, hm, M.lf]
  have hr' : commutatorListProd₂ (M.g m) = 1 := by rw [← M.rf (M.g m), M.fg]; exact hr
  obtain ⟨t, ⟨ht1, ht2⟩, hu⟩ := h2 P hP (M.g m) hl hr'
  refine ⟨t, ⟨ht1, ?_⟩, fun t' ht' => hu t' ⟨ht'.1, ?_⟩⟩
  · rw [← M.nf, ht2, M.fg]
  · rw [← M.gf l, ← M.ng, ht'.2]

lemma list_ofFn_get_cast {α : Type} {g : ℕ} (l : List α) (h : l.length = g) :
    List.ofFn (fun i : Fin g => l.get (Fin.cast h.symm i)) = l := by
  subst h
  simp only [Fin.cast_eq_self]
  exact List.ofFn_get l

lemma ofFn_pair {α β : Type} {g : ℕ} (l : List (α × β)) (h : l.length = g) :
    List.ofFn (fun i : Fin g => ((l.get (Fin.cast h.symm i)).1, (l.get (Fin.cast h.symm i)).2)) =
      l := by
  simp only [Prod.mk.eta]
  exact list_ofFn_get_cast l h

lemma isSurfacePairList_ofFn_of_surfaceSystem (U : Subgroup F) (g : ℕ) (a b : Fin g → U) (h : SurfSys p U g a b) :
    isSurfacePairList p U (List.ofFn fun i => (a i, b i)) := by
  obtain ⟨-, h1, h2⟩ := h
  refine ⟨by rw [commutatorListProd₂, List.map_ofFn]; exact h1, fun P _ _ hP m hm hr => ?_⟩
  simp only [List.length_ofFn] at hm
  have hr' := hr
  rw [commutatorListProd₂, ← list_ofFn_get_cast m hm, List.map_ofFn] at hr'
  obtain ⟨t, ⟨ht0, ht1, ht2⟩, hu⟩ := h2 P hP (fun i => (m.get (Fin.cast hm.symm i)).1)
    (fun i => (m.get (Fin.cast hm.symm i)).2) hr'
  have key : ∀ t : U →* P, (List.ofFn fun i => (a i, b i)).map (Prod.map t t) = m ↔
      (∀ i, t (a i) = (m.get (Fin.cast hm.symm i)).1) ∧
        ∀ i, t (b i) = (m.get (Fin.cast hm.symm i)).2 := by
    intro t
    conv_lhs => rw [← ofFn_pair m hm]
    rw [List.map_ofFn, List.ofFn_inj, funext_iff]
    simp only [Function.comp_apply, Prod.map_apply, Prod.ext_iff, forall_and]
  exact ⟨t, ⟨ht0, (key t).2 ⟨ht1, ht2⟩⟩, fun t' ht' => hu t' ⟨ht'.1, (key t').1 ht'.2⟩⟩

lemma to_sys (U : Subgroup F) (g : ℕ) (hg : 2 ≤ g) (l : List (U × U)) (hl : l.length = g)
    (h : isSurfacePairList p U l) :
    SurfSys p U g (fun i => (l.get (Fin.cast hl.symm i)).1)
      (fun i => (l.get (Fin.cast hl.symm i)).2) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨hg, ?_, fun P _ _ hP α β hr => ?_⟩
  · have e := h1
    rw [commutatorListProd₂, ← list_ofFn_get_cast l hl, List.map_ofFn] at e
    exact e
  · obtain ⟨t, ⟨ht0, ht1⟩, hu⟩ := h2 P hP (List.ofFn fun i => (α i, β i)) (by simp [hl])
      (by rw [commutatorListProd₂, List.map_ofFn]; exact hr)
    have key : ∀ t : U →* P, l.map (Prod.map t t) = List.ofFn (fun i => (α i, β i)) ↔
        (∀ i, t (l.get (Fin.cast hl.symm i)).1 = α i) ∧
          ∀ i, t (l.get (Fin.cast hl.symm i)).2 = β i := by
      intro t
      conv_lhs => rw [← ofFn_pair l hl]
      rw [List.map_ofFn, List.ofFn_inj, funext_iff]
      simp only [Function.comp_apply, Prod.map_apply, Prod.ext_iff, forall_and]
    exact ⟨t, ⟨ht0, (key t).1 ht1⟩, fun t' ht' => hu t' ⟨ht'.1, (key t').2 ht'.2⟩⟩

noncomputable def padicMonoidHomOfIsHom (U : Subgroup F) (lam : F → ℤ_[p]) (h : IsHom p U lam) :
    U →* Multiplicative ℤ_[p] :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (lam x)) (fun x y => by
    rw [Subgroup.coe_mul, h.2 _ x.2 _ y.2, ofAdd_add])

lemma om_eq_pairListForm_ofFn (U : Subgroup F) {g : ℕ} (a b : Fin g → U) (lam lam' : F → ℤ_[p])
    (h : IsHom p U lam) (h' : IsHom p U lam') :
    om p a b lam lam' = pairListForm (padicMonoidHomOfIsHom p U lam h) (padicMonoidHomOfIsHom p U lam' h')
      (List.ofFn fun i => (a i, b i)) := by
  simp [om, pairListForm, List.map_ofFn, List.sum_ofFn, padicMonoidHomOfIsHom]

end

end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceNormalForm

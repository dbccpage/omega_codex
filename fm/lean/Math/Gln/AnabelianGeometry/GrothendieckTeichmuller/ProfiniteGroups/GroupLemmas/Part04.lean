import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries

namespace PadicSections.GrothendieckTeichmullerTheory
open ModuliFrameLemmas

private lemma TwistDisjointness.symm {I : Type} {L : List (Set I)} {A : Set I} {x y : I}
    (h : Sib L A x y) : Sib L A y x := by
  rcases h with h | ⟨B, h1, h2, h3, h4⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨B, h1, h2, h4, h3⟩

private lemma TwistDisjointness.trans {I : Type} {L : List (Set I)} (hl : Lam L) {A : Set I} {x y z : I}
    (h : Sib L A x y) (h' : Sib L A y z) : Sib L A x z := by
  rcases h with rfl | ⟨B, h1, h2, h3, h4⟩
  · exact h'
  rcases h' with rfl | ⟨C, c1, c2, c3, c4⟩
  · exact Or.inr ⟨B, h1, h2, h3, h4⟩
  rcases hl B h1 C c1 with e | e | e
  · exact Or.inr ⟨C, c1, c2, e h3, c4⟩
  · exact Or.inr ⟨B, h1, h2, h3, e c4⟩
  · exact (Set.disjoint_left.1 e h4 c3).elim

private lemma TwistDisjointness.cvx {I : Type} {o : I ↪ ℝ} {L : List (Set I)} (hi : ∀ A ∈ L, Itv o A)
    {A : Set I} {x y z : I} (h : Sib L A x y) (h1 : o x ≤ o z) (h2 : o z ≤ o y) :
    Sib L A x z := by
  rcases h with rfl | ⟨B, b1, b2, b3, b4⟩
  · exact Or.inl (o.injective (le_antisymm h1 h2))
  · exact Or.inr ⟨B, b1, b2, b3, hi B b1 x b3 y b4 z h1 h2⟩

private lemma TwistDisjointness.ord {I J : Type} {o : I ↪ ℝ} {L : List (Set I)} (hi : ∀ A ∈ L, Itv o A)
    {A : Set I} {k k' : J ↪ I} (hs : ∀ j, Sib L A (k' j) (k j))
    (hu : ∀ i j, Sib L A (k i) (k j) → i = j) (hu' : ∀ i j, Sib L A (k' i) (k' j) → i = j)
    (i j : J) (h : o (k i) < o (k j)) : o (k' i) < o (k' j) := by
  by_contra hn
  have hn := not_lt.1 hn
  have : i = j := by
    rcases le_total (o (k j)) (o (k' i)) with e | e
    · exact hu i j (TwistDisjointness.cvx hi (TwistDisjointness.symm (hs i)) h.le e)
    · exact (hu' j i (TwistDisjointness.cvx hi (hs j) hn e)).symm
  subst this
  exact lt_irrefl _ h

private lemma TwistDisjointness.sub {I J : Type} {L : List (Set I)}
    {A : Set I} {k k' : J ↪ I} (hs : ∀ j, Sib L A (k' j) (k j))
    (hu : ∀ i j, Sib L A (k i) (k j) → i = j) (hu' : ∀ i j, Sib L A (k' i) (k' j) → i = j)
    {B : Set I} (hB : ∀ C ∈ L, AreCompatibleSets C B) :
    k ⁻¹' B ⊆ k' ⁻¹' B ∨ ((k ⁻¹' B).Subsingleton ∧ (k' ⁻¹' B).Subsingleton) := by
  refine or_iff_not_imp_left.2 fun hn => ?_
  obtain ⟨j, h1, h2⟩ := Set.not_subset.1 hn
  have h1 : k j ∈ B := h1
  have h2 : k' j ∉ B := h2
  rcases hs j with e | ⟨C, c1, c2, c3, c4⟩
  · exact (h2 (e ▸ h1)).elim
  rcases hB C c1 with e | e | e
  · exact (h2 (e c3)).elim
  · exact ⟨fun x hx y hy => hu x y (Or.inr ⟨C, c1, c2, e hx, e hy⟩),
      fun x hx y hy => hu' x y (Or.inr ⟨C, c1, c2, e hx, e hy⟩)⟩
  · exact (Set.disjoint_left.1 e c4 h1).elim

theorem TwistDisjointness.di (H : PureBraidPremises) (htw : TwistStatement) : RepresentativeIndependence₂ := by
  intro I J _ o L a g A k k' ht hr hs
  have : Finite J := Finite.of_injective k k.injective
  have hd := (htw I o L a g ht).1
  obtain ⟨hf, hl, hi⟩ := ht
  have hu : ∀ i j, Sib L A (k i) (k j) → i = j := fun i j h =>
    (hr.2.2 (k i) (hr.2.1 i)).unique (Or.inl rfl) h
  have hu' : ∀ i j, Sib L A (k' i) (k' j) → i = j := fun i j h =>
    hu i j (TwistDisjointness.trans hl (TwistDisjointness.trans hl (TwistDisjointness.symm (hs i)) h) (hs j))
  have hs' : ∀ j, Sib L A (k j) (k' j) := fun j => TwistDisjointness.symm (hs j)
  obtain ⟨f, hf1, hf2⟩ := ((H.fr I o a).2.2 g hf).2.2.2.2 J k
  obtain ⟨f', hf1', hf2'⟩ := ((H.fr I o a).2.2 g hf).2.2.2.2 J k'
  have F := (H.fr J (k.trans o) (fg k a)).2.2 f hf1
  have F' := (H.fr J (k'.trans o) (fg k' a)).2.2 f' hf1'
  obtain ⟨q, hq, hqq⟩ := F.2.2.2.1 (k'.trans o) (fg k' a) f'
    (fun i j => ⟨TwistDisjointness.ord hi hs hu hu' i j, TwistDisjointness.ord hi hs' hu' hu i j⟩) hf1'
  refine ⟨q, hq, ?_⟩
  rw [hd]
  refine (H.h1.cl (G (M I)) (G (M J))).2.2.1 (profinitePathMap (fg k')) (profinitePathMap (fg k)) _ q ?_
  rintro _ ⟨B, ⟨hB, hc⟩, rfl⟩
  rw [hf2 B hB, hf2' B hB]
  have key : k' ⁻¹' B = k ⁻¹' B ∨ ((k ⁻¹' B).Subsingleton ∧ (k' ⁻¹' B).Subsingleton) := by
    rcases TwistDisjointness.sub hs hu hu' hc with e | e
    · rcases TwistDisjointness.sub hs' hu' hu hc with e' | e'
      · exact Or.inl (Set.Subset.antisymm e' e)
      · exact Or.inr e'.symm
    · exact Or.inr e
  rcases key with e | ⟨e, e'⟩
  · rw [e]
    exact hqq _ fun i hi' l hl' x h1 h2 => hB (k i) hi' (k l) hl' (k x) h1 h2
  · rw [F.2.1 _ (Or.inl e), F'.2.1 _ (Or.inl e'), mul_one, mul_inv_cancel]

end PadicSections.GrothendieckTeichmullerTheory

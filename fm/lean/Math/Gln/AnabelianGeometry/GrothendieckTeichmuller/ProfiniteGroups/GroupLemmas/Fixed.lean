import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part06

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open ModuliFrameLemmas
section
variable {I J : Type} {o : I ↪ ℝ} {L : List (Set I)} {A : Set I}

theorem MultitwistFixedGroup.symm {i j : I} (h : Sib L A i j) : Sib L A j i :=
  h.imp Eq.symm fun ⟨B, a, b, c, d⟩ => ⟨B, a, b, d, c⟩

theorem MultitwistFixedGroup.trans (hl : Lam L) {i j m : I} (h : Sib L A i j) (h' : Sib L A j m) : Sib L A i m := by
  rcases h with rfl | ⟨B, a, b, c, d⟩
  · exact h'
  rcases h' with rfl | ⟨B', a', b', c', d'⟩
  · exact .inr ⟨B, a, b, c, d⟩
  rcases hl B a B' a' with h | h | h
  · exact .inr ⟨B', a', b', h c, d'⟩
  · exact .inr ⟨B, a, b, c, h d'⟩
  · exact (Set.disjoint_left.1 h d c').elim

theorem MultitwistFixedGroup.mem {i j : I} (h : Sib L A i j) (hj : j ∈ A) : i ∈ A := by
  rcases h with rfl | ⟨B, -, b, c, -⟩
  · exact hj
  · exact b.1 c

theorem MultitwistFixedGroup.btw (hi : ∀ B ∈ L, Itv o B) {i j m : I} (h : Sib L A i j) (h1 : o i ≤ o m)
    (h2 : o m ≤ o j) : Sib L A m j := by
  rcases h with rfl | ⟨B, a, b, c, d⟩
  · exact .inl (o.injective (le_antisymm h2 h1))
  · exact .inr ⟨B, a, b, hi B a i c j d m h1 h2, d⟩

theorem MultitwistFixedGroup.sat (hl : Lam L) (hA : A ∈ L ∨ A = Set.univ) {S : Set I} (hS : S ⊆ A)
    (h : ∀ i ∈ S, ∀ m, Sib L A m i → m ∈ S) : ∀ D ∈ L, AreCompatibleSets D S := by
  intro D hD
  by_cases h1 : A ⊆ D
  · exact .inr (.inl (hS.trans h1))
  by_cases hd : Disjoint D S
  · exact .inr (.inr hd)
  obtain ⟨z, z1, z2⟩ := Set.not_disjoint_iff.1 hd
  have h2 : D ⊆ A := by
    rcases hA with hA | rfl
    · rcases hl D hD A hA with h | h | h
      · exact h
      · exact (h1 h).elim
      · exact (Set.disjoint_left.1 h z1 (hS z2)).elim
    · exact Set.subset_univ _
  exact .inl fun m hm => h z z2 m (.inr ⟨D, hD, ⟨h2, h1⟩, hm, z1⟩)

theorem MultitwistFixedGroup.sibling_saturated_diff {w : I} (hu : ∀ i, Sib L A i w → i = w) {S : Set I}
    (h : ∀ i ∈ S, ∀ m, Sib L A m i → m ∈ S) : ∀ i ∈ S \ {w}, ∀ m, Sib L A m i → m ∈ S \ {w} := by
  intro i hi m hm
  refine ⟨h i hi.1 m hm, fun e => hi.2 ?_⟩
  obtain rfl : m = w := e
  exact hu i (MultitwistFixedGroup.symm hm)

theorem MultitwistFixedGroup.interval_of_mem_or_univ (hi : ∀ B ∈ L, Itv o B) (hA : A ∈ L ∨ A = Set.univ) : Itv o A := by
  rcases hA with hA | rfl
  · exact hi A hA
  · intro _ _ _ _ _ _ _; trivial

def MultitwistFixedGroup.C (o : I ↪ ℝ) (L : List (Set I)) (A : Set I) (k : J ↪ I) (j : J) : Set I :=
  {i | ∃ j', o (k j) ≤ o (k j') ∧ Sib L A i (k j')}

variable {k : J ↪ I}

theorem MultitwistFixedGroup.pre (hr : IsChildRepresentative L A k) (j : J) :
    k ⁻¹' MultitwistFixedGroup.C o L A k j = {j' | o (k j) ≤ o (k j')} := by
  ext m
  refine ⟨fun ⟨j', h1, h2⟩ => ?_, fun h => ⟨m, h, .inl rfl⟩⟩
  obtain rfl : m = j' := (hr.2.2 _ (hr.2.1 m)).unique (.inl rfl) h2
  exact h1

theorem MultitwistFixedGroup.interval_childCluster (hi : ∀ B ∈ L, Itv o B) (hr : IsChildRepresentative L A k) (j : J) :
    Itv o (MultitwistFixedGroup.C o L A k j) := by
  rintro i ⟨j1, a1, b1⟩ i2 ⟨j2, -, b2⟩ m h1 h2
  have hm : m ∈ A := MultitwistFixedGroup.interval_of_mem_or_univ hi hr.1 i (MultitwistFixedGroup.mem b1 (hr.2.1 _)) i2 (MultitwistFixedGroup.mem b2 (hr.2.1 _)) m h1 h2
  obtain ⟨j3, b3, -⟩ := hr.2.2 m hm
  rcases le_total (o m) (o (k j1)) with h | h
  · exact ⟨j1, a1, MultitwistFixedGroup.btw hi b1 h1 h⟩
  rcases le_total (o (k j1)) (o (k j3)) with h' | h'
  · exact ⟨j3, a1.trans h', b3⟩
  · exact ⟨j1, a1, MultitwistFixedGroup.symm (MultitwistFixedGroup.btw hi (MultitwistFixedGroup.symm b3) h' h)⟩

theorem MultitwistFixedGroup.eqC [Finite J] (hr : IsChildRepresentative L A k) {u v : J} (hv : v ≠ u)
    (hu : ∀ i, Sib L A i (k u) → i = k u) (hl : ∀ i, o i ≤ o (k u)) {B : Set I} (huB : k u ∈ B)
    (hB : Itv o B) (hc : ∀ D ∈ L, AreCompatibleSets D B ∧ AreCompatibleSets D (B \ {k u})) : ∃ j, B = MultitwistFixedGroup.C o L A k j := by
  have hBA : B ⊆ A := by
    rcases hr.1 with hA | rfl
    · rcases (hc A hA).1 with h3 | h3 | h3
      · rcases (hc A hA).2 with h4 | h4 | h4
        · exact ((h4 (hr.2.1 u)).2 rfl).elim
        · intro z hz
          by_cases e : z = k u
          · exact e ▸ hr.2.1 u
          · exact h4 ⟨hz, e⟩
        · exact (Set.disjoint_left.1 h4 (hr.2.1 v)
            ⟨h3 (hr.2.1 v), fun e => hv (k.injective e)⟩).elim
      · exact h3
      · exact (Set.disjoint_left.1 h3 (hr.2.1 u) huB).elim
    · exact Set.subset_univ _
  have hs : ∀ i ∈ B, ∀ m, Sib L A m i → m ∈ B := by
    rintro i hi m (rfl | ⟨D, a, b, c, d⟩)
    · exact hi
    rcases (hc D a).1 with h | h | h
    · exact h c
    · rw [hu m (.inr ⟨D, a, b, c, h huB⟩)]; exact huB
    · exact (Set.disjoint_left.1 h d hi).elim
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image (k ⁻¹' B) (fun j => o (k j)) (Set.toFinite _)
    ⟨u, huB⟩
  refine ⟨j, Set.ext fun z => ⟨fun hz => ?_, fun ⟨j', h1, h2⟩ => ?_⟩⟩
  · obtain ⟨j', h, -⟩ := hr.2.2 z (hBA hz)
    exact ⟨j', hmin j' (hs z hz _ (MultitwistFixedGroup.symm h)), h⟩
  · exact hs _ (hB _ hj _ huB _ h1 (hl _)) z h2

theorem MultitwistFixedGroup.core (H : PureBraidPremises) (hfxl : LastPointFixedGroup) (htw : TwistStatement) [Finite I] {a : M I} {g}
    (ht : Tor o L a g) (hr : IsChildRepresentative L A k) {u v : J} (hv : v ≠ u)
    (hu : ∀ i, Sib L A i (k u) → i = k u) (hl : ∀ i, o i ≤ o (k u)) :
    dec L a g ⊓ PointPushingSubgroup (k u) a = cl (Set.range fun j : {j // j ≠ u} =>
      g (MultitwistFixedGroup.C o L A k j) * (g (MultitwistFixedGroup.C o L A k j \ {k u}))⁻¹) := by
  have : Finite J := Finite.of_injective k k.injective
  have htr := ((H.fr I o a).2.2 g ht.1).2.1
  apply le_antisymm
  · rintro p ⟨h1, h2⟩
    have hc : Commute (multiTwist L g ^ 1) p := by
      refine Commute.pow_left (Commute.list_prod_left _ _ ?_) 1
      intro z hz
      obtain ⟨D, hD, rfl⟩ := List.mem_map.1 hz
      exact h1.2 _ ⟨D, hD, rfl⟩
    refine LastPointFixed.le' ?_ (hfxl I o L a g (k u) 1 ht hl one_pos p h2 hc)
    rintro _ ⟨B, b1, b2, b3, rfl⟩
    obtain ⟨j, rfl⟩ := MultitwistFixedGroup.eqC hr hv hu hl b1 b2 b3
    by_cases e : j = u
    · subst e
      have hs : (MultitwistFixedGroup.C o L A k j).Subsingleton := Set.subsingleton_of_forall_eq (k j) <| by
        rintro z ⟨j', c1, c2⟩
        rw [o.injective (le_antisymm (hl (k j')) c1)] at c2
        exact hu z c2
      rw [htr _ (Or.inl hs), htr _ (Or.inl (hs.anti Set.sdiff_subset))]
      simp
    · exact LastPointFixed.sub ⟨⟨j, e⟩, rfl⟩
  · have key : ∀ j, (∀ D ∈ L, AreCompatibleSets D (MultitwistFixedGroup.C o L A k j)) ∧
        ∀ D ∈ L, AreCompatibleSets D (MultitwistFixedGroup.C o L A k j \ {k u}) := by
      intro j
      have h1 : MultitwistFixedGroup.C o L A k j ⊆ A := fun z ⟨j', _, c⟩ => MultitwistFixedGroup.mem c (hr.2.1 _)
      have h2 : ∀ i ∈ MultitwistFixedGroup.C o L A k j, ∀ m, Sib L A m i → m ∈ MultitwistFixedGroup.C o L A k j :=
        fun i ⟨j', c1, c2⟩ m hm => ⟨j', c1, MultitwistFixedGroup.trans ht.2.1 hm c2⟩
      exact ⟨MultitwistFixedGroup.sat ht.2.1 hr.1 h1 h2,
        MultitwistFixedGroup.sat ht.2.1 hr.1 (Set.sdiff_subset.trans h1) (MultitwistFixedGroup.sibling_saturated_diff hu h2)⟩
    have hi := MultitwistFixedGroup.interval_childCluster ht.2.2 hr
    refine le_inf ?_ fun p hp => (LastPointFixed.gen H ht 1 hl (LastPointFixed.le' ?_ hp)).1
    · rw [(htw I o L a g ht).1]
      refine LastPointFixed.le' ?_
      rintro _ ⟨j, rfl⟩
      exact mul_mem (LastPointFixed.sub ⟨_, ⟨hi j, (key j).1⟩, rfl⟩)
        (inv_mem (LastPointFixed.sub ⟨_, ⟨LastPointFixed.interval_diff_max (hi j) hl, (key j).2⟩, rfl⟩))
    · rintro _ ⟨j, rfl⟩
      exact LastPointFixed.sub ⟨MultitwistFixedGroup.C o L A k j, ⟨u, hl _, .inl rfl⟩, hi j,
        fun D hD => ⟨(key j).1 D hD, (key j).2 D hD⟩, rfl⟩
end

theorem MultitwistFixedGroup.pu (H : PureBraidPremises) (hfxl : LastPointFixedGroup) (htw : TwistStatement) {I : Type} [Finite I] {o : I ↪ ℝ} {a : M I} {g}
    (hg : Frm o a g) {u v : I} (hv : v ≠ u) (hl : ∀ i, o i ≤ o u) :
    PointPushingSubgroup u a = cl (Set.range fun i : {i // i ≠ u} =>
      g {k | o i ≤ o k} * (g ({k | o i ≤ o k} \ {u}))⁻¹) := by
  have hs : ∀ i j : I, Sib [] Set.univ i j → i = j := by
    intro i j; simp [Sib]
  have hr : IsChildRepresentative [] Set.univ (Function.Embedding.refl I) :=
    ⟨.inr rfl, fun _ => trivial, fun i _ => ⟨i, .inl rfl, fun j h => (hs _ _ h).symm⟩⟩
  have h := MultitwistFixedGroup.core H hfxl htw (L := []) ⟨hg, by simp [Lam], by simp⟩ hr hv
    (fun i => hs i _) hl
  have e : ∀ j, MultitwistFixedGroup.C o [] Set.univ (Function.Embedding.refl I) j = {k | o j ≤ o k} :=
    fun j => MultitwistFixedGroup.pre (o := o) hr j
  simp only [e] at h
  refine Eq.trans (inf_eq_right.2 fun p hp => ?_).symm h
  exact ⟨hp.1, by rintro _ ⟨D, hD, -⟩; simp at hD⟩

theorem MultitwistFixedGroup.fx (H : PureBraidPremises) (hfxl : LastPointFixedGroup) (htw : TwistStatement) : FX := by
  intro I J _ o L a g A k u ht hr hu
  have : Finite J := Finite.of_injective k k.injective
  obtain ⟨o', ho', hl⟩ := ((H.ord I).1 L ht.2.1).2.1 (k u)
  have hdec : ∀ g', (∀ D ∈ L, g' D = g D) → dec L a g = dec L a g' := by
    intro g' h
    unfold dec
    rw [Set.image_congr (s := {D | D ∈ L}) h]
  constructor
  · intro h3
    have : Nontrivial J := Finite.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨v, hv⟩ := exists_ne u
    obtain ⟨g', hg', hgg⟩ := (H.ro I a o').1 o L g ht ho'
    obtain ⟨g'', hg'', hdn⟩ := ((H.fr I o' a).2.2 g' hg').2.2.2.2 J k
    have hf := LastPointFixed.free H hg'' h3 u (fun i => hl (k i))
    rw [hdec g' hgg, MultitwistFixedGroup.core H hfxl htw ⟨hg', ht.2.1, ho'⟩ hr hv hu hl,
      MultitwistFixedGroup.pu H hfxl htw hg'' hv (fun i => hl (k i))]
    have e : (fun i : {i // i ≠ u} => g'' {m | (k.trans o') i ≤ (k.trans o') m} *
        (g'' ({m | (k.trans o') i ≤ (k.trans o') m} \ {u}))⁻¹) = profinitePathMap (fg k) ∘
        fun j : {j // j ≠ u} =>
          g' (MultitwistFixedGroup.C o' L A k j) * (g' (MultitwistFixedGroup.C o' L A k j \ {k u}))⁻¹ := by
      funext j
      have hi := MultitwistFixedGroup.interval_childCluster ho' hr j.1
      have e1 : k ⁻¹' {k u} = {u} := Set.ext fun z => k.injective.eq_iff
      simp only [Function.comp_apply, map_mul, map_inv]
      rw [hdn _ hi, hdn _ (LastPointFixed.interval_diff_max hi hl), Set.preimage_sdiff, MultitwistFixedGroup.pre hr, e1]
      rfl
    rw [e] at hf ⊢
    rw [Set.range_comp, ← (H.h1.cl _ _).1]
    exact (((H.h2.freenessUniversalProperty _ _ _ _).2.2.1 _).1 hf).2.bijOn_image
  · intro h2
    obtain ⟨v, hv, hvv⟩ := (Nat.card_eq_two_iff' u).1 h2
    have hs : ∀ i ∈ A \ {k u}, Sib L A i (k v) := by
      intro i hi
      obtain ⟨j, hj, -⟩ := hr.2.2 i hi.1
      rwa [hvv j (by rintro rfl; exact hi.2 (hu i hj))] at hj
    have hsat := MultitwistFixedGroup.sibling_saturated_diff hu (S := A) fun i hi m hm => MultitwistFixedGroup.mem hm hi
    have hcp := MultitwistFixedGroup.sat ht.2.1 hr.1 Set.sdiff_subset hsat
    obtain ⟨g', hg', hgg⟩ := (H.ro I a o').1 o ((A \ {k u}) :: L) g ⟨ht.1, by
        intro B hB D hD
        rcases List.mem_cons.1 hB with rfl | hB <;> rcases List.mem_cons.1 hD with rfl | hD
        · exact .inl le_rfl
        · rcases hcp D hD with h | h | h
          exacts [.inr (.inl h), .inl h, .inr (.inr h.symm)]
        · exact hcp B hB
        · exact ht.2.1 B hB D hD,
      List.forall_mem_cons.2 ⟨fun i hi j hj m h1 h2 => hsat j hj m (MultitwistFixedGroup.btw ht.2.2
        (MultitwistFixedGroup.trans ht.2.1 (hs i hi) (MultitwistFixedGroup.symm (hs j hj))) h1 h2), ht.2.2⟩⟩
      (List.forall_mem_cons.2 ⟨LastPointFixed.interval_diff_max (MultitwistFixedGroup.interval_of_mem_or_univ ho' hr.1) hl, ho'⟩)
    obtain ⟨e1, hgg⟩ := List.forall_mem_cons.1 hgg
    have e2 : g' A = g A := by
      rcases hr.1 with h | h
      · exact hgg A h
      · rw [((H.fr I o' a).2.2 g' hg').2.1 A (.inr h), ((H.fr I o a).2.2 g ht.1).2.1 A (.inr h)]
    have e3 : MultitwistFixedGroup.C o' L A k v = A := by
      refine Set.ext fun z => ⟨fun ⟨j', _, c⟩ => MultitwistFixedGroup.mem c (hr.2.1 _), fun hz => ?_⟩
      by_cases e : z = k u
      · exact ⟨u, hl _, .inl e⟩
      · exact ⟨v, le_rfl, hs z ⟨hz, e⟩⟩
    rw [hdec g' hgg, MultitwistFixedGroup.core H hfxl htw ⟨hg', ht.2.1, ho'⟩ hr hv hu hl, ← e1, ← e2]
    congr 1
    ext y
    refine ⟨?_, fun h => ⟨⟨v, hv⟩, by simp only [e3]; exact h.symm⟩⟩
    rintro ⟨⟨j, hj⟩, rfl⟩
    obtain rfl := hvv j hj
    simp only [e3]; rfl

end PadicSections.GrothendieckTeichmullerTheory
end

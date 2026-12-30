import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Part03
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GrothendieckTeichmuller.Lemmas

namespace PadicSections.GrothendieckTeichmullerTheory
open ModuliFrameLemmas

theorem NodeKernel.le {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] {S T : Set P}
    (h : S ⊆ cl T) : cl S ≤ cl T :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 h)
    (Subgroup.isClosed_topologicalClosure _)

theorem NodeKernel.kill (H : PureBraidPremises) {P Q : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P]
    [Group Q] [TopologicalSpace Q] [IsProfiniteGroup Q] (f : P →ₜ* Q) {S : Set P} {x : P}
    (h : ∀ t ∈ S, f t = 1) (hx : x ∈ cl S) : f x = 1 := by
  have h1 : ∀ s : P, (1 : P →ₜ* Q) s = 1 := fun _ => rfl
  have := (H.h1.cl P Q).2.2.1 f 1 S 1 (by intro s hs; simp [h s hs, h1]) x hx
  simpa [h1] using this

section
variable {I J : Type} {L : List (Set I)} {A : Set I}

theorem NodeKernel.symm {x y : I} (h : Sib L A x y) : Sib L A y x := by
  rcases h with h | ⟨B, h1, h2, h3, h4⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨B, h1, h2, h4, h3⟩

theorem NodeKernel.trans (hl : Lam L) {x y z : I} (h : Sib L A x y) (h' : Sib L A y z) :
    Sib L A x z := by
  rcases h with rfl | ⟨B, h1, h2, h3, h4⟩
  · exact h'
  rcases h' with rfl | ⟨C, c1, c2, c3, c4⟩
  · exact Or.inr ⟨B, h1, h2, h3, h4⟩
  rcases hl B h1 C c1 with c | c | c
  · exact Or.inr ⟨C, c1, c2, c h3, c4⟩
  · exact Or.inr ⟨B, h1, h2, h3, c c4⟩
  · exact (Set.disjoint_left.1 c h4 c3).elim

theorem NodeKernel.inj {k : J ↪ I} (hk : IsChildRepresentative L A k) (x y : J) (h : Sib L A (k x) (k y)) : x = y :=
  (hk.2.2 _ (hk.2.1 x)).unique (Or.inl rfl) h

theorem NodeKernel.cp {C : Set I} (hC : ∀ B ∈ L, AreCompatibleSets B C) (hA : A ∈ L ∨ A = Set.univ) : AreCompatibleSets A C := by
  rcases hA with h | rfl
  · exact hC A h
  · exact Or.inr (Or.inl (Set.subset_univ _))

theorem NodeKernel.mem {C : Set I} (hA : A ∈ L ∨ A = Set.univ) (h : A ⊂ C) : A ∈ L :=
  hA.resolve_right fun e => h.2 (e ▸ Set.subset_univ _)

theorem NodeKernel.pre {k : J ↪ I} (hk : IsChildRepresentative L A k) {C : Set I}
    (h : A ⊆ C ∨ ∀ x ∈ C, ∀ y ∈ C, x ∈ A → Sib L A x y) :
    (k ⁻¹' C).Subsingleton ∨ k ⁻¹' C = Set.univ := by
  rcases h with h | h
  · exact Or.inr (Set.eq_univ_of_forall fun j => h (hk.2.1 j))
  · exact Or.inl fun x hx y hy => NodeKernel.inj hk x y (h _ hx _ hy (hk.2.1 x))

theorem NodeKernel.preimage_subsingleton_or_eq_univ (hl : Lam L) {k : J ↪ I} (hk : IsChildRepresentative L A k) {C : Set I} (hC : C ∈ L) :
    (k ⁻¹' C).Subsingleton ∨ k ⁻¹' C = Set.univ := by
  refine NodeKernel.pre hk ?_
  by_cases h : A ⊆ C
  · exact Or.inl h
  refine Or.inr fun x hx y hy hA => ?_
  rcases NodeKernel.cp (fun B hB => hl B hB C hC) hk.1 with c | c | c
  · exact (h c).elim
  · exact Or.inr ⟨C, hC, ⟨c, h⟩, hx, hy⟩
  · exact (Set.disjoint_left.1 c hA hx).elim

variable [Finite I] {o : I ↪ ℝ} {a : M I} {g : Set I → G (M I)}

theorem NodeKernel.forget_twist_eq_one (H : PureBraidPremises) (ht : Tor o L a g) (k : J ↪ I) {C : Set I} (hC : Itv o C)
    (h : (k ⁻¹' C).Subsingleton ∨ k ⁻¹' C = Set.univ) : profinitePathMap (fg k) (g C) = 1 := by
  have : Finite J := Finite.of_injective k k.injective
  obtain ⟨g', ht', hg, -⟩ := IntervalDescent.down H k ht
  rw [hg C hC]
  exact ((H.fr J _ _).2.2 g' ht'.1).2.1 _ h

theorem NodeKernel.torus_map_forget_eq_one (H : PureBraidPremises) (ht : Tor o L a g) {k : J ↪ I} (hk : IsChildRepresentative L A k) {d}
    (hd : d ∈ tor L g) : profinitePathMap (fg k) d = 1 := by
  refine NodeKernel.kill H _ ?_ hd
  rintro _ ⟨C, hC, rfl⟩
  exact NodeKernel.forget_twist_eq_one H ht k (ht.2.2 C hC) (NodeKernel.preimage_subsingleton_or_eq_univ ht.2.1 hk hC)

theorem NodeKernel.one (H : PureBraidPremises) (htw : TwistStatement) (ht : Tor o L a g) {k : J ↪ I} (hk : IsChildRepresentative L A k) {c}
    (hc : c ∈ ProfiniteFundamentalGroup (fg k a)) : ∃ d ∈ dec L a g, profinitePathMap (fg k) d = c ∧
    ∀ (J' : Type) A' (k' : J' ↪ I), IsChildRepresentative L A' k' → A' ≠ A → profinitePathMap (fg k') d = 1 := by
  have : Finite J := Finite.of_injective k k.injective
  obtain ⟨g', ht', hg, -⟩ := IntervalDescent.down H k ht
  have h0 : Tor (k.trans o) [] (fg k a) g' := ⟨ht'.1, by simp [Lam], by simp⟩
  have h1 := (htw J _ _ _ _ h0).1.le (x := c) ⟨hc, by rintro _ ⟨_, h, -⟩; simp at h⟩
  have hd := (htw I o L a g ht).1
  let S : Set (G (M I)) := {d | d ∈ dec L a g ∧
    ∀ (J' : Type) A' (k' : J' ↪ I), IsChildRepresentative L A' k' → A' ≠ A → profinitePathMap (fg k') d = 1}
  have h2 : c ∈ cl (profinitePathMap (fg k) '' S) := by
    refine NodeKernel.le ?_ h1
    rintro _ ⟨B, ⟨hB, -⟩, rfl⟩
    by_cases hb : B.Subsingleton ∨ B = Set.univ
    · rw [((H.fr J _ _).2.2 g' ht'.1).2.1 _ hb]
      exact one_mem _
    obtain ⟨C, rfl, hC, hcp⟩ := H.li I J k o L B ht.2.1 ht.2.2 hB (by
      intro D hD
      rcases NodeKernel.preimage_subsingleton_or_eq_univ ht.2.1 hk hD with h | h
      · by_cases e : Disjoint (k ⁻¹' D) B
        · exact Or.inr (Or.inr e)
        · obtain ⟨x, hx, hx'⟩ := Set.not_disjoint_iff.1 e
          exact Or.inl fun y hy => h hx hy ▸ hx'
      · exact Or.inr (Or.inl (h ▸ Set.subset_univ _)))
    refine CuspTwistClosures.self ⟨g C, ⟨hd.ge (CuspTwistClosures.self ⟨C, ⟨hC, hcp⟩, rfl⟩), ?_⟩, hg C hC⟩
    intro J' A' k' hk' hne
    have hCA : C ⊆ A := by
      rcases NodeKernel.cp hcp hk.1 with e | e | e
      · exact (hb (NodeKernel.pre hk (Or.inl e))).elim
      · exact e
      · exact (hb (NodeKernel.pre hk (Or.inr fun x hx _ _ h =>
          (Set.disjoint_left.1 e h hx).elim))).elim
    refine NodeKernel.forget_twist_eq_one H ht k' hC (NodeKernel.pre hk' ?_)
    rcases NodeKernel.cp hcp hk'.1 with e | e | e
    · exact Or.inl e
    · refine Or.inr fun x hx y hy _ => ?_
      by_cases s : A' ⊆ A
      · have s' : A' ⊂ A := s.ssubset_of_ne hne
        exact (hb (NodeKernel.pre hk (Or.inr fun x hx y hy _ =>
          Or.inr ⟨A', NodeKernel.mem hk'.1 s', s', e hx, e hy⟩))).elim
      · have hA : A ∈ L := hk.1.resolve_right fun e => s (e ▸ Set.subset_univ _)
        rcases NodeKernel.cp (fun B hB => ht.2.1 B hB A hA) hk'.1 with r | r | r
        · exact (s r).elim
        · exact Or.inr ⟨A, hA, ⟨r, s⟩, hCA hx, hCA hy⟩
        · exact (Set.disjoint_left.1 r (e hx) (hCA hx)).elim
    · exact Or.inr fun x hx _ _ h => (Set.disjoint_left.1 e h hx).elim
  obtain ⟨d, h3, rfl⟩ := ((H.h1.cl _ _).1 (profinitePathMap (fg k)) S).ge h2
  exact ⟨d, hd.ge (NodeKernel.le (fun s hs => hd.le hs.1) h3), rfl, fun J' A' k' hk' hne =>
    NodeKernel.kill H _ (fun s hs => hs.2 J' A' k' hk' hne) h3⟩

theorem NodeKernel.up (hdi : RepresentativeIndependence₂) (ht : Tor o L a g) {k : J ↪ I} (hk : IsChildRepresentative L A k) {d}
    (hd : d ∈ dec L a g) (h : profinitePathMap (fg k) d = 1) (J' : Type) (k' : J' ↪ I) (h1 : ∀ x, k' x ∈ A)
    (h2 : ∀ x y, Sib L A (k' x) (k' y) → x = y) : profinitePathMap (fg k') d = 1 := by
  choose e he using fun x => (hk.2.2 _ (h1 x)).exists
  have ei : Function.Injective e := fun x y r =>
    h2 x y (NodeKernel.trans ht.2.1 (he x) (r ▸ NodeKernel.symm (he y)))
  have hs : ∀ j, Sib L A (Function.extend e k' k j) (k j) := by
    intro j
    by_cases r : ∃ x, e x = j
    · obtain ⟨x, rfl⟩ := r
      rw [ei.extend_apply]
      exact he x
    · exact Or.inl (Function.extend_apply' _ _ _ r)
  let m : J ↪ I := ⟨Function.extend e k' k, fun x y r =>
    NodeKernel.inj hk x y (NodeKernel.trans ht.2.1 (NodeKernel.symm (hs x)) (r ▸ hs y))⟩
  obtain ⟨q, -, hq⟩ := hdi I J o L a g A k m ht hk hs
  have hm : k' = (⟨e, ei⟩ : J' ↪ J).trans m := by
    ext x
    exact (ei.extend_apply _ _ x).symm
  rw [hm, fg_trans, profinitePathMap_comp, hq d hd, h, mul_one, mul_inv_cancel, map_one]

theorem NodeKernel.fib (H : PureBraidPremises) (hfx : FX) [Nontrivial I] (ht : Tor o L a g) (u : I) {d}
    (hd : d ∈ dec L a g ⊓ PointPushingSubgroup u a)
    (h : ∀ A (J : Type) (k : J ↪ I), IsChildRepresentative L A k → profinitePathMap (fg k) d = 1) : d ∈ tor L g := by
  have triv := ((H.fr I o a).2.2 g ht.1).2.1
  obtain ⟨A, ⟨hA, huA, hn⟩, hmin⟩ := (wellFounded_lt (α := Set I)).has_min
    {A | (A ∈ L ∨ A = Set.univ) ∧ u ∈ A ∧ A.Nontrivial}
    ⟨Set.univ, Or.inr rfl, trivial, Set.nontrivial_univ⟩
  have s1 : ∀ i, Sib L A i u → i = u := by
    rintro i (e | ⟨B, hB, hBA, hi, hu⟩)
    · exact e
    · by_contra e
      exact hmin B ⟨Or.inl hB, hu, i, hi, u, hu, e⟩ hBA
  obtain ⟨S, hk⟩ := ((H.ord I).1 L ht.2.1).2.2 A hA
  generalize Function.Embedding.subtype (· ∈ S) = k at hk
  obtain ⟨j, hj⟩ := (hk.2.2 u huA).exists
  obtain rfl := s1 _ (NodeKernel.symm hj)
  obtain ⟨f3, f2⟩ := hfx I _ o L a g A k j ht hk s1
  by_cases c : 3 ≤ Nat.card {x // x ∈ S}
  · rw [(f3 c).injOn hd (one_mem _) ((h A _ k hk).trans (map_one _).symm)]
    exact one_mem _
  have oth : ∀ x ∈ A \ {k j}, ∃ i, i ≠ j ∧ Sib L A x (k i) := by
    intro x hx
    obtain ⟨i, hi⟩ := (hk.2.2 x hx.1).exists
    exact ⟨i, fun e => hx.2 (s1 x (e ▸ hi)), hi⟩
  have c2 : Nat.card {x // x ∈ S} = 2 := by
    obtain ⟨x, hx, e⟩ := hn.exists_ne (k j)
    obtain ⟨i, hi, -⟩ := oth x ⟨hx, e⟩
    have := Finite.one_lt_card_iff_nontrivial.2 ⟨i, j, hi⟩
    omega
  obtain ⟨v, -, hv⟩ := (Nat.card_eq_two_iff' j).1 c2
  have sb : ∀ x ∈ A \ {k j}, ∀ y ∈ A \ {k j}, Sib L A x y := by
    intro x hx y hy
    obtain ⟨i, hi, si⟩ := oth x hx
    obtain ⟨i', hi', si'⟩ := oth y hy
    rw [hv i hi] at si
    rw [hv i' hi'] at si'
    exact NodeKernel.trans ht.2.1 si (NodeKernel.symm si')
  refine NodeKernel.le ?_ ((f2 c2).le hd)
  rintro _ rfl
  refine mul_mem ?_ (inv_mem ?_)
  · rcases hA with r | r
    · exact CuspTwistClosures.self ⟨A, r, rfl⟩
    · rw [triv _ (Or.inr r)]
      exact one_mem _
  rcases (A \ {k j}).subsingleton_or_nontrivial with r | ⟨x, hx, y, hy, r⟩
  · rw [triv _ (Or.inl r)]
    exact one_mem _
  obtain ⟨B0, b1, b2, b3, -⟩ := (sb x hx y hy).resolve_left r
  obtain ⟨B, ⟨hB, hBA, hxB⟩, hmax⟩ := (wellFounded_gt (α := Set I)).has_min
    {B | B ∈ L ∧ B ⊂ A ∧ x ∈ B} ⟨B0, b1, b2, b3⟩
  refine CuspTwistClosures.self ⟨B, hB, congrArg g (Set.Subset.antisymm ?_ ?_)⟩
  · refine fun z hz => ⟨hBA.1 hz, ?_⟩
    rintro rfl
    exact hx.2 (s1 x (Or.inr ⟨B, hB, hBA, hxB, hz⟩))
  · intro z hz
    rcases sb x hx z hz with rfl | ⟨C, c1, c2, c3, c4⟩
    · exact hxB
    by_contra e
    rcases ht.2.1 B hB C c1 with s | s | s
    · exact hmax C ⟨c1, c2, c3⟩ ⟨s, fun t => e (t c4)⟩
    · exact e (s c4)
    · exact Set.disjoint_left.1 s hxB c3
end

theorem NodeKernel.two (H : PureBraidPremises) (htw : TwistStatement) (hfx : FX) (n : ℕ) : ∀ (I : Type) [Finite I],
    Nat.card I = n → ∀ o L (a : M I) g, Tor o L a g → ∀ d ∈ dec L a g,
    (∀ A, A ∈ L ∨ A = Set.univ → ∀ (J : Type) (k : J ↪ I), (∀ x, k x ∈ A) →
      (∀ x y, Sib L A (k x) (k y) → x = y) → profinitePathMap (fg k) d = 1) → d ∈ tor L g := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro I _ hn o L a g ht d hd h
  by_cases h2 : Nat.card I ≤ 2
  · have h1 : d ∈ ProfiniteFundamentalGroup a := hd.1
    rw [(H.on I a a).1 h2, Subgroup.mem_bot] at h1
    exact h1 ▸ one_mem _
  have : Nontrivial I := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨u⟩ : Nonempty I := inferInstance
  have hlt : Nat.card {i // i ≠ u} < n := hn ▸ Finite.card_subtype_lt (x := u) (by simp)
  obtain ⟨j, hj⟩ : ∃ j, j = Function.Embedding.subtype (· ≠ u) := ⟨_, rfl⟩
  obtain ⟨g', ht', hg, -⟩ := IntervalDescent.down H j ht
  have im : g' '' {A | A ∈ L.map (j ⁻¹' ·)} ⊆ profinitePathMap (fg j) '' (g '' {A | A ∈ L}) := by
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hB
    exact ⟨_, ⟨A, hA, rfl⟩, hg A (ht.2.2 A hA)⟩
  have h3 : profinitePathMap (fg j) d ∈ tor (L.map (j ⁻¹' ·)) g' := by
    refine ih _ hlt _ rfl _ _ _ _ ht' _ ⟨mem_Pi.2 (P.map _ (mem_Pi.1 hd.1)), ?_⟩ ?_
    · intro s hs
      obtain ⟨t, h4, rfl⟩ := im hs
      rw [← map_mul, hd.2 t h4, map_mul]
    · intro A' hA' J k k1 k2
      obtain ⟨A, ⟨hA, rfl⟩, hmin⟩ := (wellFounded_lt (α := Set I)).has_min
        {A | (A ∈ L ∨ A = Set.univ) ∧ j ⁻¹' A = A'} (by
          rcases hA' with r | rfl
          · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 r
            exact ⟨A, Or.inl hA, rfl⟩
          · exact ⟨Set.univ, Or.inr rfl, rfl⟩)
      rw [← profinitePathMap_comp, ← fg_trans]
      refine h A hA J _ k1 ?_
      rintro x y (e | ⟨B, hB, hBA, hx, hy⟩)
      · exact (k.trans j).injective e
      · exact k2 x y (Or.inr ⟨j ⁻¹' B, List.mem_map.2 ⟨B, hB, rfl⟩,
          (Set.preimage_mono hBA.1).ssubset_of_ne fun e => hmin B ⟨Or.inl hB, e⟩ hBA, hx, hy⟩)
  obtain ⟨t, h5, h6⟩ := ((H.h1.cl _ _).1 (profinitePathMap (fg j)) _).ge
    (NodeKernel.le (fun s hs => CuspTwistClosures.self (im hs)) h3)
  have h5 : t ∈ tor L g := h5
  have h7 : t ∈ dec L a g := by
    refine (htw I o L a g ht).1.ge (NodeKernel.le ?_ h5)
    rintro _ ⟨A, hA, rfl⟩
    exact CuspTwistClosures.self ⟨A, ⟨ht.2.2 A hA, fun B hB => ht.2.1 B hB A hA⟩, rfl⟩
  have h8 : d * t⁻¹ ∈ dec L a g := mul_mem hd (inv_mem h7)
  have h9 : profinitePathMap (fg j) (d * t⁻¹) = 1 := by rw [map_mul, map_inv, h6, mul_inv_cancel]
  subst hj
  have := NodeKernel.fib H hfx ht u (d := d * t⁻¹) ⟨h8, h8.1, h9⟩ (fun A J k hk => by
    rw [map_mul, map_inv, NodeKernel.torus_map_forget_eq_one H ht hk h5, h A hk.1 J k hk.2.1 (NodeKernel.inj hk),
      mul_inv_cancel])
  simpa using mul_mem this h5

theorem NodeKernel.nd (H : PureBraidPremises) (htw : TwistStatement) (htl : ForgetOntoCentralisers) (hfx : FX) (hdi : RepresentativeIndependence₂) : CentraliserNodeExtension := by
  intro I _ o L a g ht
  refine ⟨fun J A k hk c hc => NodeKernel.one H htw ht hk hc, fun d hd => ⟨fun h A hA => ?_, fun h => ?_⟩⟩
  · obtain ⟨S, hk⟩ := ((H.ord I).1 L ht.2.1).2.2 A hA
    exact ⟨_, _, hk, NodeKernel.torus_map_forget_eq_one H ht hk h⟩
  · refine NodeKernel.two H htw hfx _ I rfl o L a g ht d hd fun A hA => ?_
    obtain ⟨J, k, hk, h1⟩ := h A hA
    exact NodeKernel.up hdi ht hk hd h1

end PadicSections.GrothendieckTeichmullerTheory

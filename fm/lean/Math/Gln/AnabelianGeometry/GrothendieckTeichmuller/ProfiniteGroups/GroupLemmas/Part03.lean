import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries

namespace PadicSections.GrothendieckTeichmullerTheory
open ModuliFrameLemmas

theorem CuspTwistClosures.self {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P] {S : Set P} {t : P}
    (h : t ∈ S) : t ∈ cl S :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure h)

theorem CuspTwistClosures.map_eq_one_of_mem_closure (H : PureBraidPremises) {P Q : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P]
    [Group Q] [TopologicalSpace Q] [IsProfiniteGroup Q] (f : P →ₜ* Q) {t x : P} (h : f t = 1)
    (hx : x ∈ cl {t}) : f x = 1 := by
  have h1 : ∀ s : P, (1 : P →ₜ* Q) s = 1 := fun _ => rfl
  have := (H.h1.cl P Q).2.2.1 f 1 {t} 1 (by rintro s rfl; simp [h, h1]) x hx
  simpa [h1] using this

theorem CuspTwistClosures.disj (H : PureBraidPremises) {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P]
    (w : P →ₜ* ProfiniteInt₃) {t t' : P} (h : w t = zi 1) (h' : w t' = zi 0) : cl {t} ⊓ cl {t'} = ⊥ := by
  have h0 : zi 0 = 1 := by simp [zi]
  rw [eq_bot_iff]
  rintro x ⟨hx, hx'⟩
  have h1 := CuspTwistClosures.map_eq_one_of_mem_closure H w (h'.trans h0) hx'
  obtain ⟨z1, -, z3, -, -, -, -, z8, -⟩ := H.h1.zp P ProfiniteInt₃ t
  obtain ⟨m, rfl⟩ := z8.ge hx
  rw [(z3 w m).1, h, H.h1.zh.2.2.1] at h1
  rw [Subgroup.mem_bot, h1, ← h0, z1, zpow_zero]

def CuspTwistClosures.two {I : Type} {u v : I} (h : v ≠ u) : Bool ↪ I :=
  ⟨fun b => cond b u v, by
    rintro (_ | _) (_ | _) e
    · rfl
    · exact (h e).elim
    · exact (h e.symm).elim
    · rfl⟩

theorem CuspTwistClosures.node (hfx : FX) {I : Type} [Finite I] {o L} {a : M I} {g} (ht : Tor o L a g)
    {A : Set I} {u v : I} (h : v ≠ u) (hA : A ∈ L ∨ A = Set.univ) (hu : u ∈ A) (hv : v ∈ A)
    (h1 : ∀ B ∈ L, B ⊂ A → u ∈ B → ∀ i ∈ B, i = u) (h2 : ∀ i ∈ A, i ≠ u → Sib L A i v) :
    dec L a g ⊓ PointPushingSubgroup u a = cl {g A * (g (A \ {u}))⁻¹} := by
  have s1 : ∀ i, Sib L A i u → i = u := by
    rintro i (e | ⟨B, hB, hBA, hi, hu⟩)
    · exact e
    · exact h1 B hB hBA hu i hi
  refine (hfx I Bool o L a g A (CuspTwistClosures.two h) true ht ⟨hA, ?_, ?_⟩ s1).2 (by simp)
  · rintro (_ | _)
    · exact hv
    · exact hu
  · intro i hi
    by_cases e : i = u
    · subst e
      refine ⟨true, Or.inl rfl, ?_⟩
      rintro (_ | _) hs
      · rcases hs with e | ⟨B, hB, hBA, hi, hv⟩
        · exact (h e.symm).elim
        · exact (h (h1 B hB hBA hi v hv)).elim
      · rfl
    · refine ⟨false, h2 i hi e, ?_⟩
      rintro (_ | _) hs
      · rfl
      · exact (e (s1 i hs)).elim

theorem CuspTwistClosures.key (H : PureBraidPremises) (hfx : FX) {I : Type} [Finite I] {o L} {a : M I} {g}
    (ht : Tor o L a g) {u : I} {p : Option I} (hp : p ≠ some u) (hL : cuspCondition₂ u p ∈ L) :
    dec L a g ⊓ PointPushingSubgroup u a = cl {g (cuspCondition₂ u p)} := by
  have triv := ((H.fr I o a).2.2 g ht.1).2.1
  cases p with
  | some p =>
    have h : p ≠ u := fun e => hp (by rw [e])
    have hs : (({u, p} : Set I) \ {u}).Subsingleton := by
      rintro x ⟨hx | hx, hx'⟩ y ⟨hy | hy, hy'⟩
      · exact (hx' hx).elim
      · exact (hx' hx).elim
      · exact (hy' hy).elim
      · exact hx.trans hy.symm
    rw [CuspTwistClosures.node hfx ht (A := {u, p}) h (Or.inl hL) (by simp) (by simp), triv _ (Or.inl hs),
      inv_one, mul_one]
    · rfl
    · intro B _ hB hu i hi
      rcases hB.1 hi with e | e
      · exact e
      · refine (hB.2 ?_).elim
        rintro x (rfl | rfl)
        · exact hu
        · exact e ▸ hi
    · rintro i (e | e) hi
      · exact (hi e).elim
      · exact Or.inl e
  | none =>
    by_cases hv : ∃ v, v ≠ u
    · obtain ⟨v, h⟩ := hv
      rw [CuspTwistClosures.node hfx ht (A := Set.univ) h (Or.inr rfl) (by simp) (by simp),
        triv _ (Or.inr rfl), one_mul, ← Set.compl_eq_univ_sdiff, cl, cl, ← Set.inv_singleton,
        Subgroup.closure_inv]
      · rfl
      · intro B hB hBA hu i hi
        by_contra e
        rcases ht.2.1 B hB _ hL with c | c | c
        · exact c hu rfl
        · refine hBA.2 fun x _ => ?_
          by_cases ex : x = u
          · exact ex ▸ hu
          · exact c ex
        · exact Set.disjoint_left.1 c hi e
      · intro i _ hi
        exact Or.inr ⟨_, hL, ⟨Set.subset_univ _, fun c => c (Set.mem_univ u) rfl⟩, hi, h⟩
    · push Not at hv
      have : Subsingleton I := ⟨fun x y => (hv x).trans (hv y).symm⟩
      have hP : ProfiniteFundamentalGroup a = ⊥ := (H.on I a a).1
        ((Finite.card_le_one_iff_subsingleton.2 this).trans (by norm_num))
      rw [dec, hP, bot_inf_eq, bot_inf_eq, eq_comm, eq_bot_iff]
      intro x hx
      exact CuspTwistClosures.map_eq_one_of_mem_closure H (ContinuousMonoidHom.id _)
        (triv _ (Or.inl Set.subsingleton_of_subsingleton)) hx

theorem CuspTwistClosures.frame (H : PureBraidPremises) {I : Type} [Finite I] {a : M I} {A : Set I} {t}
    (h : IsClusterTwist A a t) : ∃ o g, Tor o [A] a g ∧ g A = t := by
  have hl : Lam [A] := by
    intro B hB C hC
    rw [List.mem_singleton] at hB hC
    exact Or.inl (hB.trans hC.symm).le
  obtain ⟨o, ho⟩ := ((H.ord I).1 [A] hl).1
  obtain ⟨g, hg, e⟩ := (H.ro I a o).2 A t h (ho A (by simp))
  exact ⟨o, g, ⟨hg, hl, ho⟩, e⟩

theorem CuspTwistClosures.apart (H : PureBraidPremises) {I : Type} [Finite I] {a : M I} {u p : I} {q : Option I} {t t'}
    (hp : p ≠ u) (hq : q ≠ some u) (hqp : q ≠ some p) (h : IsClusterTwist (cuspCondition₂ u (some p)) a t)
    (h' : IsClusterTwist (cuspCondition₂ u q) a t') : cl {t} ⊓ cl {t'} = ⊥ := by
  cases q with
  | some q =>
    have h1 : q ≠ u := fun e => hq (by rw [e])
    have h2 : q ≠ p := fun e => hqp (by rw [e])
    obtain ⟨⟨w, hw⟩, hh⟩ := H.wd.2 I u p p q hp.symm h2.symm
    refine CuspTwistClosures.disj H w ?_ ?_
    · rw [(hh w hw).2 _ a t h]; simp [cnt, cuspCondition₂, h1, h2]
    · rw [(hh w hw).2 _ a t' h']; simp [cnt, cuspCondition₂, hp, h2.symm]
  | none =>
    by_cases hv : ∃ v, v ≠ u ∧ v ≠ p
    · obtain ⟨v, h1, h2⟩ := hv
      obtain ⟨⟨w, hw⟩, hh⟩ := H.wd.2 I u p u v hp.symm h1.symm
      refine CuspTwistClosures.disj H w ?_ ?_
      · rw [(hh w hw).2 _ a t h]; simp [cnt, cuspCondition₂, h1, h2]
      · rw [(hh w hw).2 _ a t' h']; simp [cnt, cuspCondition₂]
    · obtain ⟨o, g, ht, rfl⟩ := CuspTwistClosures.frame H h
      have hu : cuspCondition₂ u (some p) = Set.univ := by
        refine Set.eq_univ_of_forall fun v => ?_
        by_contra e
        exact hv ⟨v, fun c => e (Or.inl c), fun c => e (Or.inr c)⟩
      rw [eq_bot_iff]
      intro x hx
      exact CuspTwistClosures.map_eq_one_of_mem_closure H (ContinuousMonoidHom.id _)
        (((H.fr I o a).2.2 g ht.1).2.1 _ (Or.inr hu)) hx.1

theorem CuspTwistClosures.cu (H : PureBraidPremises) (hab : MultiTwistAuxStatement) (hte : TorusEmbedsInAbelianisation) (hfxl : LastPointFixedGroup) (htw : TwistStatement) (htl : ForgetOntoCentralisers) (hfx : FX) : CuspGroups₅ := by
  intro I _ a u p hp
  have hin : ∀ t, IsClusterTwist (cuspCondition₂ u p) a t → t ∈ PointPushingSubgroup u a := by
    intro t h
    obtain ⟨o, g, ht, rfl⟩ := CuspTwistClosures.frame H h
    exact ((CuspTwistClosures.key H hfx ht hp (by simp)).ge (CuspTwistClosures.self rfl)).2
  refine ⟨fun t h => ⟨hin t h, fun t' h' => ?_, fun k hk c hc hm => ?_,
    fun q t' hq hqp h' => ?_⟩, ?_⟩
  · have e : profinitePathMap (fg (Function.Embedding.subtype (· ≠ u))) t = 1 := (hin t h).2
    have e' : profinitePathMap (fg (Function.Embedding.subtype (· ≠ u))) t' = 1 := (hin t' h').2
    obtain ⟨o, g, ht, rfl⟩ := CuspTwistClosures.frame H h
    obtain ⟨o', g', ht', rfl⟩ := CuspTwistClosures.frame H h'
    obtain ⟨c, hc, hh⟩ := (htl I _ (Function.Embedding.subtype (· ≠ u)) o _ a g ht).2 o' g' ht'
      (fun A hA => by rw [List.mem_singleton.1 hA, e, e'])
    exact ⟨c, hc, hh _ (by simp)⟩
  · obtain ⟨o, g, ht, rfl⟩ := CuspTwistClosures.frame H h
    refine (CuspTwistClosures.key H hfx ht hp (by simp)).le ⟨(htw I o _ a g ht).2 k hk c hc.1 ?_, hc⟩
    simpa [multiTwist, tor] using hm
  · cases p with
    | some p => exact CuspTwistClosures.apart H (fun e => hp (by rw [e])) hq hqp h h'
    | none =>
      cases q with
      | none => exact (hqp rfl).elim
      | some q =>
        rw [inf_comm]
        exact CuspTwistClosures.apart H (fun e => hq (by rw [e])) hp hqp.symm h' h
  · rintro τ ⟨o, L, g, k, ht, hL, hk, rfl⟩
    refine ⟨g (cuspCondition₂ u p), (((H.fr I o a).2.2 g ht.1).1 _ (ht.2.2 _ hL)).2, fun c hc => ?_⟩
    rw [← CuspTwistClosures.key H hfx ht hp hL]
    constructor
    · intro h
      refine ⟨(htw I o L a g ht).2 k hk c hc.1 ?_, hc⟩
      rw [← h.eq, mul_inv_cancel_right]
      refine pow_mem (Subgroup.list_prod_mem _ fun x hx => ?_) k
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hx
      exact CuspTwistClosures.self ⟨A, hA, rfl⟩
    · intro h
      refine Commute.pow_left (Commute.list_prod_left _ _ fun x hx => ?_) k
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hx
      exact h.1.2 _ ⟨A, hA, rfl⟩

end PadicSections.GrothendieckTeichmullerTheory

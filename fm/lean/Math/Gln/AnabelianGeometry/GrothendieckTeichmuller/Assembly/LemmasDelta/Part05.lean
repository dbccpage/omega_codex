import Gln.AnabelianGeometry.GrothendieckTeichmuller.Assembly.LemmasDelta.Part03

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.X.D
open Polynomial
section
variable {m : ProfiniteInt₃} {B : Fam} {K L : Type} [Field K] [Field L] [Algebra K L] {s : InductionStepSetting m B K L}

theorem ev_mono {p q : ∀ Fo, At s Fo → Prop} (h : s.BasePointDataPredicateHolds p) (k : ∀ Fo a, p Fo a → q Fo a) : s.BasePointDataPredicateHolds q := by
  obtain ⟨F, f, H⟩ := h
  exact ⟨F, f, fun Fo a b c => k _ _ (H Fo a b c)⟩

theorem ev_and {p q : ∀ Fo, At s Fo → Prop} (h : s.BasePointDataPredicateHolds p) (k : s.BasePointDataPredicateHolds q) : s.BasePointDataPredicateHolds fun Fo a => p Fo a ∧ q Fo a := by
  obtain ⟨F, f, H⟩ := h
  obtain ⟨F', f', H'⟩ := k
  exact ⟨F ∪ F', ⟨f.1.union f'.1, fun g t => t.elim (f.2 g) (f'.2 g)⟩, fun Fo a b c =>
    ⟨H Fo a (Set.union_subset_iff.1 b).1 c, H' Fo a (Set.union_subset_iff.1 b).2 c⟩⟩

theorem ev_all {p : ∀ Fo, At s Fo → Prop} (k : ∀ Fo a, p Fo a) : s.BasePointDataPredicateHolds p :=
  ⟨∅, ⟨Set.finite_empty, fun _ t => t.elim⟩, fun Fo _ _ c => k Fo c⟩

theorem eventually_isFormTuple_of_injective {U : Set (SurfaceForm₂ K)} (f : U.Finite) (d : ∀ g ∈ U, g.2.2.natDegree ≤ s.d) :
    s.BasePointDataPredicateHolds fun Fo _ => ∀ (N : Type) (g : N → SurfaceForm₂ K), (∀ i, g i ∈ U) → Function.Injective g → IsFormTuple s.d Fo g := by
  refine ⟨Set.image2 (· - ·) U U \ {0}, ⟨(f.image2 _ f).subset Set.sdiff_subset, ?_⟩, fun Fo _ h _ N g a b =>
    ⟨fun i => d _ (a i), fun i j t => h ⟨⟨_, a i, _, a j, rfl⟩, sub_ne_zero.2 (b.ne t)⟩⟩⟩
  rintro _ ⟨⟨a, ha, b, hb, rfl⟩, t⟩
  exact ⟨t, (natDegree_sub_le_of_le (d a ha) (d b hb)).trans (max_self _).le⟩

theorem inj_of {I : Type} {g : I → SurfaceForm₂ K} {b : I ↪ L} (h : ∀ i, b i = val s (g i)) : Function.Injective g :=
  fun i j e => b.injective (by rw [h, h, e])
end

theorem polynomialFamily_h1 : H1 := by
  classical
  intro lim al mv sw m B K L _ _ _ s I _ b
  choose lf hlf uq using (al m B K L s).1
  have ld : ∀ b, (lf b).2.2.natDegree ≤ s.d := fun b => natDegree_le_of_degree_le (hlf b).1.2.le
  have v0 : ∀ i, b i = val s (lf (b i)) := fun i => (hlf _).2.symm
  have std : ∀ Fo (a : At s Fo) e, a.ga b e ↔ a.IsGaugeAtValues (fun i => lf (b i)) b e := fun Fo a e =>
    ⟨fun ⟨g, h, k⟩ => (funext fun i => uq (b i) (g i) ⟨h i, (k.2.1 i).symm⟩ : g = fun i => lf (b i)) ▸ k,
      fun k => ⟨_, fun i => (hlf _).1, k⟩⟩
  refine ⟨ev_mono (eventually_isFormTuple_of_injective (Set.finite_range fun i => lf (b i)) (by rintro _ ⟨i, rfl⟩; exact ld _)) fun Fo a h => ?_,
    ev_all fun Fo a e ⟨g, _, k⟩ => (((mv m B K L s Fo a I g k.1).2.2 b k.2.1).2 e k).1, fun g hg => ?_⟩
  · simp only [std]
    exact ((mv m B K L s Fo a I _ (h I _ (fun i => ⟨i, rfl⟩) (inj_of v0))).2.2 b v0).1
  refine ev_mono (eventually_isFormTuple_of_injective ((Set.finite_range fun i => lf (b i)).union (Set.finite_range g))
    (by rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩); exacts [ld _, (hg i).1])) fun Fo a h e => ?_
  let t : Finset I → I → SurfaceForm₂ K := fun S i => if i ∈ S then g i else lf (b i)
  have tv : ∀ S i, b i = val s (t S i) := fun S i => by
    simp only [t]; split_ifs; exacts [(hg i).2, v0 i]
  have tm : ∀ S i, t S i ∈ (Set.range fun i => lf (b i)) ∪ Set.range g := fun S i => by
    simp only [t]; split_ifs; exacts [.inr ⟨i, rfl⟩, .inl ⟨i, rfl⟩]
  have ex : ∀ S, ∃! e, a.IsGaugeAtValues (t S) b e := fun S =>
    ((mv m B K L s Fo a I _ (h I _ (tm S) (inj_of (tv S)))).2.2 b (tv S)).1
  have key : ∀ S, a.IsGaugeAtValues (t ∅) b e ↔ a.IsGaugeAtValues (t S) b e := fun S => by
    induction S using Finset.induction_on with
    | empty => rfl
    | insert u S hu ih =>
      by_cases q : g u = t S u
      · have : t (insert u S) = t S := funext fun i => by
          by_cases r : i = u
          · rw [r, ← q]; simp [t]
          · simp [t, r]
        rwa [this]
      let j : I ↪ Option I := Function.Embedding.some.trans (Equiv.swap none (some u)).toEmbedding
      have j1 : j u = none := by simp [j]
      have j2 : ∀ i ≠ u, j i = some i := fun i r => by simp [j, Equiv.swap_apply_def, r]
      let G' : Option I → SurfaceForm₂ K := fun o => o.elim (g u) (t S)
      have e2 : G' ∘ j = t (insert u S) := funext fun i => by
        by_cases r : i = u
        · rw [r, Function.comp, j1]; simp [t, G']
        · rw [Function.comp, j2 i r]; simp [t, G', r]
      have n : ∀ i, g u ≠ t S i := fun i r =>
        q (b.injective (((hg u).2.trans (congrArg (val s) r)).trans (tv S i).symm) ▸ r)
      have := sw lim al mv m B K L s Fo a I G' u j b (h _ G' (by rintro (_ | i); exacts [.inr ⟨u, rfl⟩, tm S i]) (by
        rintro (_ | i) (_ | i') r
        exacts [rfl, absurd r (n i'), absurd r.symm (n i), congrArg some (inj_of (tv S) r)])) j1 j2
      rw [e2] at this
      obtain ⟨e1, h1, -⟩ := ex S
      obtain ⟨e3, h3, -⟩ := ex (insert u S)
      exact ih.trans ⟨fun k => this e e3 k h3 ▸ h3, fun k => this e1 e h1 k ▸ h1⟩
  have := Fintype.ofFinite I
  have := key Finset.univ
  simp only [t, Finset.notMem_empty, if_false, Finset.mem_univ, if_true] at this
  exact (std Fo a e).trans this

theorem polynomialFamily_h2 : H2 := by
  intro al mv sm d1 m B K L _ _ _ s I _
  choose lf hlf uq using (al m B K L s).1
  have ld : ∀ b, (lf b).2.2.natDegree ≤ s.d := fun b => natDegree_le_of_degree_le (hlf b).1.2.le
  have one : ∀ (b b' : I ↪ L) (g' : I → SurfaceForm₂ K) (c : K[X]) (δ : SurfaceForm₂ K),
      (∀ i, (g' i).2.2.natDegree ≤ s.d ∧ b' i = val s (g' i)) →
      (∀ (ι : K →+* ℂ) z i, fv ι (g' i) z = c.eval₂ ι z.1 * fv ι (lf (b i)) z + fv ι δ z) →
      s.BasePointDataPredicateHolds fun _ a => ∀ e, a.ga b e ↔ a.ga b' e := fun b b' g' c δ h H =>
    ev_mono (ev_and (ev_and (d1 m B K L s I b).1 (d1 m B K L s I b').1) (ev_and
      ((d1 m B K L s I b).2.2 _ fun i => ⟨ld _, (hlf _).2.symm⟩) ((d1 m B K L s I b').2.2 g' h)))
      fun Fo a ⟨⟨⟨e1, h1, _⟩, e2, h2, _⟩, k1, k2⟩ e => by
        have := fun e e' p q => sm m B K L s Fo a I _ g' c δ b b' H e e' ((k1 e).1 p) ((k2 e').1 q)
        exact ⟨fun k => this e e2 k h2 ▸ h2, fun k => this e1 e h1 k ▸ h1⟩
  have aff : ∀ (k : K) (d : L) (xs : List K) (b b' : I ↪ L), (∀ i, b' i = algebraMap K L k *
      (xs.map fun x => s.α - algebraMap K L x).prod * b i + d) → s.BasePointDataPredicateHolds fun _ a => ∀ e, a.ga b e ↔ a.ga b' e := by
    intro k d xs
    induction xs with
    | nil =>
      exact fun b b' h => one b b' (fun i => k • lf (b i) + lf d) (C k) (lf d)
        (fun i => ⟨natDegree_add_le_of_degree_le ((natDegree_smul_le _ _).trans (ld _)) (ld _), by
          rw [val, formValue_add, formValue_smul, ← val, ← val, (hlf _).2, (hlf _).2, h]; simp⟩)
        fun ι z i => by rw [formValue_add, formValue_smul, eval₂_C]
    | cons x xs ih =>
      intro b b' h
      have ne : s.α - algebraMap K L x ≠ 0 := fun t => by
        have := s.hd.2.2
        have := s.hd.1
        rw [sub_eq_zero.1 t, minpoly.eq_X_sub_C, natDegree_X_sub_C] at *; omega
      let b2 : I ↪ L := ⟨fun i => (s.α - algebraMap K L x) * b i, fun i j e => b.injective (mul_left_cancel₀ ne e)⟩
      refine ev_mono (ev_and (one b b2 (fun i => tm x (lf (b i))) (X - C x) 0 (fun i => ⟨natDegree_tm_le _ (hlf _).1.2, by
          rw [val, fv_tm_eq_sub_mul _ _ _ (hlf _).1.1, ← val, (hlf _).2]; rfl⟩)
        fun ι z i => by rw [fv_tm_eq_sub_mul _ _ _ (hlf _).1.1, fv_zero_form]; simp) (ih b2 b' fun i => ?_))
        fun Fo a h e => (h.1 e).trans (h.2 e)
      rw [h, List.map_cons, List.prod_cons]
      change _ = _ * ((s.α - algebraMap K L x) * b i) + d
      ring
  refine fun b => ⟨fun b' e => ?_, fun J j => ev_all ?_, fun b0 h0 => ?_⟩
  · obtain ⟨c, d, -, H⟩ := Quotient.exact e
    have : ∃ c d : L, ∀ i, b' i = c * b i + d := by
      rcases subsingleton_or_nontrivial I with t | ⟨⟨i, j, t⟩⟩
      · rcases isEmpty_or_nonempty I with e | ⟨⟨i⟩⟩
        · exact ⟨1, 0, fun i => e.elim i⟩
        · exact ⟨0, b' i, fun k => by rw [Subsingleton.elim k i]; ring⟩
      · have H' : ∀ i, s.ι (b' i) = c * s.ι (b i) + d := H
        have n : s.ι (b i) - s.ι (b j) ≠ 0 := sub_ne_zero.2 ((cf s.ι b).2.ne t)
        refine ⟨(b' i - b' j) / (b i - b j), b' i - (b' i - b' j) / (b i - b j) * b i, fun k => s.ι.injective ?_⟩
        simp only [map_add, map_mul, map_sub, map_div₀, H']
        field_simp; ring
    obtain ⟨c, d, H⟩ := this
    obtain ⟨k, xs, rfl⟩ := (al m B K L s).2.2 c
    exact aff k d xs b b' H
  · rintro Fo a e e' ⟨g, h, k⟩ ⟨g', h', k'⟩
    obtain rfl : g' = g ∘ j := funext fun i =>
      (uq _ _ ⟨h' i, (k'.2.1 i).symm⟩).trans (uq _ _ ⟨h (j i), (k.2.1 (j i)).symm⟩).symm
    exact (((mv m B K L s Fo a I g k.1).2.2 b k.2.1).2 e k).2 J j e' k'
  · let g : I → SurfaceForm₂ K := fun i => (0, 0, C (b0 i))
    have v : ∀ {R : Type} [Field R] (ι : K →+* R) z i, fv ι (g i) z = ι (b0 i) := fun ι z i => by simp [g, fv]
    refine ev_mono (eventually_isFormTuple_of_injective (Set.finite_range g) (by rintro _ ⟨i, rfl⟩; simp [g])) fun Fo a h => ⟨g, fun i =>
      ⟨rfl, degree_C_le.trans_lt (by exact_mod_cast s.hd.1)⟩, h I g (fun i => ⟨i, rfl⟩)
        (inj_of (s := s) (b := b) fun i => (h0 i).trans (v _ _ i).symm), fun i => (h0 i).trans (v _ _ i).symm,
      _, 1, 1, ⟨b0, .const _ (pt s.i b0), .const _ (pt s.σ b0), fun i => (v (RingHom.id K) _ i).symm,
        fun z => ⟨cf s.i b0, funext fun i => (v s.i _ i).symm, rfl⟩,
        fun z => ⟨cf s.σ b0, funext fun i => (v s.σ _ i).symm, rfl⟩, rfl⟩,
      ⟨.const _ (pt s.i b0), fun z => ⟨cf s.i b0, funext fun i => (v s.i _ i).symm, rfl⟩, (cls_refl _).symm⟩,
      ⟨.const _ (pt s.σ b0), fun z => ⟨cf s.σ b0, funext fun i => (v s.σ _ i).symm, rfl⟩, (cls_refl _).symm⟩, ?_⟩
    rw [gmap_eq_one_of_const _ _ fun _ => rfl, gmap_eq_one_of_const _ _ fun _ => rfl]
    simp [PadicSections.GrothendieckTeichmullerTheory.mv]

end PadicSections.GrothendieckTeichmullerTheory.X.D

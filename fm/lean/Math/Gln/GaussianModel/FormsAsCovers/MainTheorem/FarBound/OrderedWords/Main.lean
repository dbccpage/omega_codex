import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.HallInequalities
import Gln.GaussianModel.FormsAsCovers.Bounds.Linear.Eigenvalues

noncomputable section

namespace FormsAsCovers.Summit.Far.Orders

open FormsAsCovers.Bound.Field hiding share piece
open GaussianFoundations.Laurent Filter Set CategoryTheory
open FreeRing (of)
open GaussianFoundations (Site)

attribute [-simp] End.mul_def End.one_def

variable {K J I A D D' : Type} [OpField K] {T : Set I} {l : Site} {x x' : A → I} {o : A}

theorem exists_sites {u d : FreeRing (A ⊕ Gen K J Site I)} {S} (p : u ∈ natural A (on S True S)) (q : d ∈ natural A (on S True S)) :
    ∃ Q ⊆ S, Q.Countable ∧ u ∈ natural A (on Q True Q) ∧ d ∈ natural A (on Q True Q) := by
  classical
  obtain ⟨s, i, p⟩ := exists_finset p; obtain ⟨t, j, q⟩ := exists_finset q
  have all {z} (m : z ∈ s ∪ t) := (Finset.mem_union.1 m).elim (@i z) (@j z)
  obtain ⟨Q, l, c, o⟩ := (lies_pi (S := S) (x := fun a : (s ∪ t).toRight.toLeft => a.1) |>.2 fun a => all (z := .inr (.inl _)) (Finset.mem_toRight.1 (Finset.mem_toLeft.1 a.2))).exists_countable
  refine ⟨Q ∪ Prod.fst '' ↑(s ∪ t).toRight.toRight.toRight, union_subset l (image_subset_iff.2 fun z m => all (z := .inr (.inr (.inr z))) (by simpa using m)),
    c.union ((Finset.countable_toSet _).image _), (fun h => ⟨polys_mono (subset_union_left.trans h) p, polys_mono (subset_union_right.trans h) q⟩) ?_⟩
  rintro (a | c | j | z) m
  exacts [trivial, (o.apply ⟨c, by simpa using m⟩).mono subset_union_left, trivial, .inr ⟨z, by simpa using m, rfl⟩]

omit [OpField K] in
theorem natural_mono {G : Type} {S S' : Set G} (l : S ⊆ S') : natural A S ≤ natural A S' := polys_mono (by rintro (a | z) m; exacts [m, l m])

omit [OpField K] in
theorem Dominates.mono {r} {S S' : Set (Gen K J Site I)} (h : Dominates r o S l x x') (sub : S' ⊆ S) : Dominates r o S' l x x' :=
  fun _ _ p q => h (natural_mono sub p) (natural_mono sub q)

theorem gens_subset {S : Set Site} : gens (J := J) {a : K | Lies S a} False (S ×ˢ T) ⊆ on S True S := by rintro (c | j | x) m; exacts [m, trivial, m.1]

def terms {L : Type} (o : A) (u d : FreeRing (A ⊕ Gen K J L I)) (l : L) (x x' : A → I) : Fin 4 → FreeRing (Gen K J L I) :=
  ![subst l x u, subst l x (u * (1 - d * of (.inl o))), subst l x' u, subst l x' (u * (1 - d * of (.inl o)))]

omit [OpField K] in
theorem sum_terms {L : Type} (r : FreeRing (Gen K J L I) → ℝ) (s : ℝ) (u d) (l : L) :
    ∑ k, ![s, -s, -s, s] k * r (terms o u d l x x' k) = s * (piece r o u d l x - piece r o u d l x') := by
  simp only [Fin.sum_univ_four, terms, Matrix.cons_val, piece]; ring

omit [OpField K] in
theorem terms_mem {L : Type} {S S'} {u d : FreeRing (A ⊕ Gen K J L I)} {l : L} (p : u ∈ natural A S) (q : d ∈ natural A S) (sub : S ⊆ S')
    (mem : ∀ a, .inr (.inr (l, x a)) ∈ S' ∧ .inr (.inr (l, x' a)) ∈ S') (k) : terms o u d l x x' k ∈ polys S' := by
  have m := mul_mem p (sub_mem (one_mem _) (mul_mem q (of_mem' (.inl o))))
  fin_cases k <;> refine map_mem (S := {z : A ⊕ _ | z.elim (fun _ => True) (· ∈ S)}) ‹_› ?_ <;> rintro (a | z) n <;> first | exact sub n | simp [mem]

section

variable [RamanujanBound.IsHard (lin K)] [SmallCategory D] [Abelian D] [RamanujanBound.Length D] [SmallCategory D'] [Abelian D'] [RamanujanBound.Length D'] {X : D} {X' : D'}
  {ρ : FreeRing (Gen K J Site I) →+* End X} {ρ' : FreeRing (Gen K J Site I) →+* End X'} (h : IsMixed ρ T) (mem : ∀ a, x a ∈ T ∧ x' a ∈ T)
  (idem : ∀ y ∈ ({x, x'} : Set _), IsIdempotentElem (ρ (of (.inr (.inr (l, y o)))))) (dom : Dominates (size ∘ ρ) o (gens {a | Lies {l}ᶜ a} False ({l}ᶜ ×ˢ T)) l x x')
include h mem idem dom

theorem IsMixed.dominates : Dominates (size ∘ ρ) o (on {l}ᶜ True {l}ᶜ) l x x' := fun u d p q => by
  obtain ⟨Q, off, c, p, q⟩ := exists_sites p q
  obtain ⟨_, _, W, σ, s⟩ := h.exists_spans h.zero T
  obtain ⟨𝒰, eig, le⟩ := (h.isMixture s).exists_eigen W (by simp [h.one]) (c.insert l) (fun k => h.exactOff s (c.insert l) (terms_mem (o := o) (x := x) (x' := x') (l := l) p q
    (by rintro (c | j | x) m; exacts [Lies.mono m (subset_insert ..), m, .inr m]) (by simp) k)) ![-1, - -1, - -1, -1]
  rw [sum_terms (size <| ρ ·), sum_terms (Bound.Field.share σ 𝒰 <| ρ ·), h.one] at le
  have := h.piece_le s W eig mem idem dom c (off · rfl) p q
  simp only [Function.comp_def] at this ⊢; linarith

theorem IsMixed.dominates_of_le (h' : IsMixed ρ' T) {C : ℝ} (pos : 0 < C)
    (among : ∀ x ∈ polys (gens univ False {z | z.2 ∈ T}), ∀ a ∈ polys (gens univ False {z | z.2 ∈ T}), size (ρ' x) - size (ρ' (x * a)) ≤ C * (size (ρ x) - size (ρ (x * a)))) :
    Dominates (size ∘ ρ') o (gens {a | Lies {l}ᶜ a} False ({l}ᶜ ×ˢ T)) l x x' := fun u d p q => by
  obtain ⟨c, e⟩ := h.hom; obtain ⟨c', e'⟩ := h'.hom
  have w : IsWord (ρ.prod ρ') := ⟨⟨c.prod c', by simp [e, e']⟩, fun _ _ => .prod (h.const ..) (h'.const ..), fun _ _ => .prod (h.wild ..) (h'.wild ..),
    fun n => .prod (h.copies n) (h'.copies n)⟩
  obtain ⟨𝔄, _, W, σ, s⟩ := w.exists_spans (fun g f z => Prod.ext (h.zero g f congr(($z).1)) (h'.zero g f congr(($z).2))) T
  have s₁ : Spans ρ T _ := s.comp (.fst ..); have s₂ : Spans ρ' T _ := s.comp (.snd ..)
  choose a _ ha using fun k => s.word (S := univ) (terms_mem (o := o) (x := x) (x' := x') (l := l) p q
    (by rintro (c | j | x) m; exacts [Nominal.lies c, m, ⟨trivial, m.2⟩]) (by simp [mem]) k)
  obtain ⟨Q, off, c, p, q⟩ := exists_sites (natural_mono gens_subset p) (natural_mono gens_subset q)
  have key := (Bound.Linear.Positive.of_le (c := ![1, -1, -1, 1]) (w := a) (i := .id _) (h.isMixture s₁) W (h'.isMixture s₂) W (fun _ _ => rfl) pos (fun x a => by
    have rep (a) : ∃ f ∈ polys (gens univ False {z | z.2 ∈ T}), σ a = ρ.prod ρ' f := (s.poly countable_empty (by simp [Nominal.lies])).imp fun _ k =>
      ⟨polys_mono (by rintro (c | j | x) m; exacts [trivial, m, m.2]) k.1, eq_of_copies k.2⟩
    obtain ⟨f, m, e⟩ := rep x; obtain ⟨g, n, k⟩ := rep a
    simpa [part, e, k] using among f m g n) fun 𝒰 eig => by
      simpa [eq_of_copies (ha _), sum_terms (Bound.Field.share ((RingHom.fst ..).comp σ) 𝒰 <| ρ ·)] using! h.piece_le s₁ W eig mem idem dom c (off · rfl) p q).total (h'.isMixture s₂) W
  simpa [eq_of_copies (ha _), sum_terms (size <| ρ' ·)] using! key

end

variable {𝒰 : Ultrafilter (Tuple (Gen K J ℕ I))}

abbrev place (p : Site → ℕ) : FreeRing (A ⊕ Gen K J Site I) →+* FreeRing (A ⊕ Gen K J ℕ I) := FreeRing.map (Sum.map id (Sum.map id (Sum.map id (Prod.map p id))))

theorem piece_place (p : Site → ℕ) (u d) : piece (rank 𝒰 <| rename 1 p ·) o u d l x = piece (rank 𝒰) o (place p u) (place p d) (p l) x := by
  have (f : FreeRing (A ⊕ Gen K J Site I)) : (rename 1 p).comp (subst l x) f = (subst (p l) x).comp (place p) f :=
    hom_congr (mem_polys f) (by rintro (a | c | z) - <;> simp [subst])
  simp only [RingHom.comp_apply] at this
  simp only [piece, this]; simp

theorem idem_of_rank {f} (k : ∀ p : Site → ℕ, rank 𝒰 (rename 1 p (f * f - f)) = 0) [SmallCategory D] [Abelian D] [RamanujanBound.Length D] {X : D} {ρ : _ →+* End X}
    (e : ∀ f, size (ρ f) = meanRank 𝒰 f) : IsIdempotentElem (ρ f) := sub_eq_zero.1 <| RamanujanBound.rank_eq_zero_iff.1 <|
  le_antisymm (by simpa [← e] using! sum_meanRank_le 1 (fun _ : Unit => 𝒰) (fun _ => f * f - f) ∅ fun p _ => by simp only [k]; simp) (RamanujanBound.rank_nonneg _)

theorem dominates_meanRank (h : ∀ l, Dominates (rank 𝒰) o (gens univ False {z | z.1 ≠ l ∧ z.2 ∈ T}) l x x') :
    Dominates (meanRank 𝒰) o (gens {a | Lies {l}ᶜ a} False ({l}ᶜ ×ˢ T)) l x x' := fun u d p q => by
  classical
  obtain ⟨s, i, p⟩ := exists_finset p; obtain ⟨t, j, q⟩ := exists_finset q
  have := sum_meanRank_le ![-1, - -1, - -1, -1] (fun _ => 𝒰) (terms o u d l x x') (insert l ((s ∪ t).toRight.toRight.toRight.image Prod.fst)) fun r inj => by
    have key {f : FreeRing (A ⊕ Gen K J Site I)} (m : f ∈ polys (↑s ∪ ↑t : Set (A ⊕ Gen K J Site I))) : place r f ∈ natural A (gens univ False {z | z.1 ≠ r l ∧ z.2 ∈ T}) := map_mem m <| by
      rintro (a | c | k | z) m <;> have n := union_subset i j m
      exacts [trivial, trivial, n, ⟨inj.ne (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simpa using m))) (by simp) n.1, n.2⟩]
    rw [sum_terms (rank 𝒰 <| rename 1 r ·), piece_place, piece_place]
    linarith [h _ (key (polys_mono subset_union_left p)) (key (polys_mono subset_union_right q))]
  rw [sum_terms] at this; linarith

structure Compares (𝒰 𝒱 : Ultrafilter (Tuple (Gen K J ℕ (Fin 3 × A)))) (o : A) : Prop where
  left : IsOrdered 𝒰
  right : IsOrdered 𝒱
  idem (l : ℕ) (b : Fin 3) : letI e : FreeRing (Gen K J ℕ (Fin 3 × A)) := of (.inr (.inr (l, b, o)))
    rank 𝒰 (e * e - e) = 0 ∧ rank 𝒱 (e * e - e) = 0
  among : ∃ D > 0, ∀ ⦃x a⦄, x ∈ polys (gens .univ False {z | z.2.1 ≠ 2}) → a ∈ polys (gens .univ False {z | z.2.1 ≠ 2}) →
    rank 𝒰 x - rank 𝒰 (x * a) ≤ D * (rank 𝒱 x - rank 𝒱 (x * a))
  null (l : Site) : Dominates (meanRank 𝒱) o (gens {a | Lies {l}ᶜ a} False ({l}ᶜ ×ˢ {z | z.1 ∈ ({0, 1} : Set _)})) l (1, ·) (0, ·)

theorem Compares.exists_le [RamanujanBound.IsHard (lin K)] {𝒰 𝒱 : Ultrafilter (Tuple (Gen K J ℕ (Fin 3 × A)))} (h : Compares 𝒰 𝒱 o) (u d : FreeRing (A ⊕ K ⊕ J))
    {ε : ℝ} (pos : 0 < ε) : ∃ l, letI i := FreeRing.map (Sum.map id (Sum.map id .inl))
      piece (rank 𝒰) o (i u) (i d) l (0, ·) ≤ piece (rank 𝒰) o (i u) (i d) l (1, ·) + ε := by
  obtain ⟨_, _, _, _, _, ρ, m, e⟩ := (h.left.restrict {z | z.1 ∈ ({0, 1} : Set _)}).exists_mixed
  obtain ⟨_, _, _, _, _, ρ', m', e'⟩ := (h.right.restrict {z | z.1 ∈ ({0, 1} : Set _)}).exists_mixed
  let i : _ →+* FreeRing (A ⊕ Gen K J Site (Fin 3 × A)) := FreeRing.map (Sum.map id (Sum.map id .inl))
  have all (f : FreeRing (A ⊕ Gen K J Site (Fin 3 × A))) : f ∈ natural A (on univ True univ) := polys_mono (by simp [subset_def, Nominal.lies]) (mem_polys f)
  obtain ⟨Q, -, c, p, q⟩ := exists_sites (all (i u)) (all (i d))
  obtain ⟨l, -, new⟩ := Site.exists_new Unit c
  have i₁ (b) := idem_of_rank (f := of (.inr (.inr (l (), b, o)))) (fun p => by simpa using (h.idem _ b).1) e
  have i₂ (b) := idem_of_rank (f := of (.inr (.inr (l (), b, o)))) (fun p => by simpa using (h.idem _ b).2) e'
  have null := h.null (l ())
  rw [← funext e'] at null
  obtain ⟨C, C0, among⟩ := h.among
  have far := m'.dominates_of_le (by simp) (by simp [i₂]) null m C0 fun x p a q => by
    have := sum_meanRank_le ![1, -1, -C, C] ![𝒰, 𝒰, 𝒱, 𝒱] ![x, x * a, x, x * a] ∅ fun r _ => by
      have k {f : FreeRing (Gen K J Site (Fin 3 × A))} (m : f ∈ polys (gens univ False {z | z.2.1 ∈ ({0, 1} : Set _)})) : rename 1 r f ∈ polys (gens univ False {z | z.2.1 ≠ 2}) :=
        map_mem m (by rintro (c | j | ⟨_, b, _⟩) m; exacts [trivial, m, by rcases m with rfl | rfl <;> simp])
      simp only [Fin.sum_univ_four, Matrix.cons_val, map_mul]; linarith [among (k p) (k q)]
    simp only [Fin.sum_univ_four, Matrix.cons_val, e, e'] at this ⊢; linarith
  have key := (m.dominates (by simp) (by simp [i₁]) far).mono (S' := on Q True Q)
    (by rintro (c | j | x) m; exacts [Lies.mono m (by simpa using new ()), m, ne_of_mem_of_not_mem (s := Q) m (new ())]) p q
  by_contra! big
  have := sum_meanRank_le (Option.elim · ε ![1, -1, -1, 1]) (fun _ => 𝒰) (Option.elim · 1 (terms o (i u) (i d) (l ()) (1, ·) (0, ·))) ∅ fun r _ => by
    have (f : FreeRing (A ⊕ K ⊕ J)) : place r (i f) = FreeRing.map (Sum.map id (Sum.map id .inl)) f := hom_congr (f := (place r).comp i) (mem_polys f) (by simp [i])
    simp only [Fintype.sum_option, Option.elim, sum_terms (rank 𝒰 <| rename 1 r ·), piece_place, this]
    linarith [big (r (l ())), mul_le_of_le_one_right pos.le (show rank 𝒰 (rename 1 r 1) ≤ 1 from (share_mem ..).2)]
  simp only [Fintype.sum_option, Option.elim, ← e, sum_terms (size <| ρ ·), map_one, size_one, m.one, Function.comp_def] at this key
  linarith

end FormsAsCovers.Summit.Far.Orders

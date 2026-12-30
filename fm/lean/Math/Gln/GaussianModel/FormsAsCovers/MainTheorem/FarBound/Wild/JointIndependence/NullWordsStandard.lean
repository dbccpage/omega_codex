import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.WordIndependence

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Orders GaussianFoundations.Laurent Filter Topology Set

variable {G A B K Φ J I α : Type} [OpField K] [OpField Φ] {L : Layout G A B} {R R' R'' : α → Rule A B} {π : Fin 3 ↪ B} {j : Gen K J ℕ (Fin 3 × I) → G} {o : I}
  {𝒰 : Ultrafilter α} {c C : NNReal} {V V' : α → Values} {X : Finset ℕ → ∀ i, Ops G (V i)} {own own' : ℕ → Set G} {m n : ℕ} {𝓖 : Set (α → System A → ℝ)} {r : ℝ}

theorem Regular.smul {t} (h : Regular L 𝒰 m t 𝓖) (pos : 0 < r) : Regular L 𝒰 m (r • t ·) 𝓖 := let ⟨P, a, P', b, s, _, N, _, soon, len, cover⟩ := h
  ⟨P, a, P', b, r * s, by positivity, r * N, by positivity, by simpa only [mul_smul] using! soon.smul pos.le, by simpa only [mul_assoc] using! len.mul r,
    cover.mono fun _ h => by simpa only [mul_smul, mul_zero] using! h.smul pos.le⟩

theorem Generic.alike {X : ∀ i, Ops G (V i)} {X' : ∀ i, Ops G (V' i)} (g : Generic Φ L j 𝒰 X own) (g' : Generic Φ L j 𝒰 X' own') (tag : L.HasCompatibleIndexing π j)
    (v : ∀ i, L.Valid (X i) ∧ (X i).HaveSameLetters j o) (v' : ∀ i, L.Valid (X' i) ∧ (X' i).HaveSameLetters j o) {l}
    (h : ∀ y, Alike 𝒰 (fun i => (R i).type L l (X i) (.image y)) fun i => r * (R' i).type L l (X' i) (.image y)) (p) :
    Alike 𝒰 (fun i => (R i).type L l (X i) p) fun i => r * (R' i).type L l (X' i) p := by
  classical
  choose _ Y y ey using fun i => (R i).exists_obeys (v i).1 l
  choose _ Z z ez using fun i => (R' i).exists_obeys (v' i).1 l
  let W : α ⊕ α → Σ V, Ops G V := Sum.elim (⟨_, Y ·⟩) (⟨_, Z ·⟩)
  obtain ⟨a, c, s, -, codes⟩ := HasUnits.codes (X := (W · |>.2)) (fun μ _ _ _ s => by
    obtain ⟨E, u, c⟩ := Roomy.exists_units ⟨.refl _, ∅, countable_empty, subset_univ _⟩ μ (s.image (Function.invFun (j <| .inl ·)))
    refine ⟨(j <| .inl <| E · ·), ?_⟩
    rintro (i | i)
    exacts [⟨by simpa using! (tag.isWord (y i) (v i).2.word).units u, fun f m u v => g.commute tag y (g.commute_const ((c u v).2 _ (Finset.mem_image_of_mem _ m)) i)⟩,
      ⟨by simpa using! (tag.isWord (z i) (v' i).2.word).units u, fun f m u v => g'.commute tag z (g'.commute_const ((c u v).2 _ (Finset.mem_image_of_mem _ m)) i)⟩]) p
  have e (i) : (Y i).type p = s * ((Y i).type _ - (Y i).type _) := (codes (.inl i)).type fun _ => id
  have e' (i) : (Z i).type p = s * ((Z i).type _ - (Z i).type _) := (codes (.inr i)).type fun _ => id
  have := (Tendsto.sub (h (a + c)) (h c)).const_mul s
  rw [sub_self, mul_zero] at this
  exact this.congr fun i => by simp only [Pi.sub_apply, ← ey, ← ez, e, e']; ring

theorem Peeling.regular (q : Peeling L n 𝒰 R (X · · |>.type) c C) (v : ∀ i, L.Valid (X (.range n) i))
    (mem : ∀ s ⊆ Finset.range n, ∀ m ∈ s, (fun i => ((X s i).comap (L.arr m)).type) ∈ 𝓖) (lt : m < n) : Regular L 𝒰 m (fun i => (R i).type L (.range m) (X (.range n) i)) 𝓖 := by
  have sub : Finset.Ico m n ⊆ .range n := by simp +contextual [Finset.subset_iff]
  have k := q.word (q.start le_rfl) le_rfl (List.nodup_range (n := m)) (by simp; omega)
  rw [show Finset.range n \ (List.range m).toFinset = .Ico m n by ext; simp [and_comm]] at k
  simp only [Rule.step_type _ (v _)] at k
  have key {V η t} {r : ℝ} {Z : Ops G V} (h : Onto (L.arrows (Finset.Ico m n).toList) η (r • Z.type) t) :
      Onto univ η (r • (Z.comap (L.arr m)).type) (t <| ·.subst (FreeRing.map (L.arr m))) := fun p => by
    have := h (p.subst (FreeRing.map (L.arr m)))
    rw [p.subst_subst (χ := FreeRing.map (L.arr m)) fun a => keep_eq (by rw [FreeRing.map_of]; exact of_mem ⟨m, by simpa, a, rfl⟩)] at this
    simpa only [Pi.smul_apply, Ops.type_comap, System.subst_univ, System.image_subst, map_one] using this
  exact ⟨_, mem _ sub m (by simpa), _, mem _ le_rfl m (by simpa), _, k.pos, (C + 1) ^ m, by positivity, fun η p => (k.onto η p).mono fun _ => key,
    k.len.trans (by simpa using (q.len _ sub).symm.mul _), q.bound.mono fun i l =>
      key ((R i).onto_multiple (v i) (fun _ a _ b => L.arrows_passive (by simp at b ⊢; omega) a) (by rw [List.length_range]; gcongr; grw [l]; simp))⟩

variable (L R' R'' X m n) in
def Latest (𝓕 : Filter α) : Prop := ∀ y, letI t (i) := (R' i).type L (.range m) (X (.range n) i)
  Alike 𝓕 (fun i => (R' i).step L [m] (t i) (.image y)) fun i => (R'' i).step L [m] (t i) (.image y)

variable (L R' R'' X m n) in
def Earlier (𝓕 : Filter α) : Prop := ∀ y,
  Alike 𝓕 (fun i => (R'' i).step L [m] ((R' i).type L (.range m) (X (.range n) i)) (.image y)) fun i => (R'' i).type L (.range (m + 1)) (X (.range n) i) (.image y)

variable (Φ L R' R'' π j o 𝒰 c C X own n 𝓖) in
structure Settled : Prop where
  generic : Nonempty (Generic Φ L j 𝒰 (X (.range n)) own)
  tag : L.HasCompatibleIndexing π j
  first : IsBox L R' j o 𝒰 c C X
  last : IsBox L R'' j o 𝒰 c C X
  cont : Continues R'' 𝒰 𝓖
  mem : ∀ s ⊆ Finset.range n, ∀ m ∈ s, (fun i => ((X s i).comap (L.arr m)).type) ∈ 𝓖

namespace Settled
variable (h : Settled Φ L R' R'' π j o 𝒰 c C X own n 𝓖)
include h

theorem next (lt : m < n) (near : ∀ p, Alike 𝒰 (fun i => (R' i).type L (.range m) (X (.range n) i) p) fun i => (R'' i).type L (.range m) (X (.range n) i) p) :
    Earlier L R' R'' X m n 𝒰 := fun y => by
  have v := h.first.valid (.range n)
  have t (Q : α → Rule A B) (i) := (Q i).step_type (l := .range m) (v i) ▸ (v i).isType.step (Q i) (.range m)
  simpa only [← Rule.step_type _ (v _), List.range_succ, (v _).isType.step_append] using
    h.cont (t R') (t R'') ((h.first.peeling n).regular v h.mem lt) ((h.last.peeling n).regular v h.mem lt) near y

theorem alike (le : m ≤ n) (latest : ∀ k < m, Latest L R' R'' X k n 𝒰) (p) :
    Alike 𝒰 (fun i => (R' i).type L (.range m) (X (.range n) i) p) fun i => (R'' i).type L (.range m) (X (.range n) i) p := by
  induction m generalizing p with | zero => exact .rfl | succ m ih => ?_
  obtain ⟨g⟩ := h.generic
  have v := h.first.valid (.range n)
  have key (y) := (latest m m.lt_succ_self y).trans (h.next le (ih (by omega) fun k _ => latest k (by omega)) y)
  simp only [← Rule.step_type _ (v _), ← (v _).isType.step_append, ← List.range_succ] at key
  have w (i) := And.intro (v i) (h.first.withLetters (.range n) i)
  simpa only [one_mul] using g.alike (R := R') (R' := R'') (l := .range (m + 1)) (r := 1) g h.tag w w (by simpa only [Rule.step_type _ (v _), one_mul] using key) p

theorem same {X' : Finset ℕ → ∀ i, Ops G (V' i)} (k : Settled Φ L R R'' π j o 𝒰 c C X' own' n 𝓖) (pos : 0 < r)
    (start : ∀ y, Alike 𝒰 (X (.range n) · |>.type (.image y)) fun i => r * (X' (.range n) i).type (.image y)) (le : m ≤ n) :
    ∀ p, Alike 𝒰 (fun i => (R'' i).type L (.range m) (X (.range n) i) p) fun i => r * (R'' i).type L (.range m) (X' (.range n) i) p := by
  have v := h.first.valid (.range n); have w := k.first.valid (.range n)
  have key {l} := h.generic.some.alike (R := R'') (R' := R'') (l := l) (r := r) k.generic.some h.tag (fun i => ⟨v i, h.first.withLetters _ i⟩) fun i => ⟨w i, k.first.withLetters _ i⟩
  induction m with | zero => exact key start | succ m ih => ?_
  have t {V} {X : Ops G V} (v : L.Valid X) (i) := (R'' i).step_type (l := .range m) v ▸ v.isType.step (R'' i) (.range m)
  have := h.cont (fun i => t (v i) i) (fun i => (t (w i) i).smul pos.le) ((h.last.peeling n).regular v h.mem le) (((k.last.peeling n).regular w k.mem le).smul pos) (ih (by omega))
  simp only [fun i => (t (w i) i).step_smul (l := [m]) (R'' i) pos] at this
  exact key (by simpa only [← Rule.step_type _ (v _), ← Rule.step_type _ (w _), List.range_succ, (v _).isType.step_append, (w _).isType.step_append] using! this)

set_option maxHeartbeats 600000 in
theorem looksStandard [Fintype B] (x : IsBox L R j o 𝒰 c C X) (agree : ∀ i m, (R i).Agrees L (L.main ((Equiv.swap 0 2).toEmbedding.trans π)) m (R' i))
    (alike : ∀ i m ⦃V⦄ ⦃X : Ops G V⦄, L.Valid X → ∃ Y, (R'' i).Cuts L m X Y ∧ Onto univ 0 (Y (π 1)).2.type (Y (π 2)).2.type) (latest : ∀ m < n, Latest L R' R'' X m n 𝒰) :
    LooksStandard j o 𝒰 n fun i => (R i).type L (.range n) (X (.range n) i) := fun _ Y eq => by
  have v := x.valid (.range n); have last := h.last.peeling n
  have len : ∀ m ≤ n, ∃ ℓ > 0, Tendsto (fun i => (R'' i).type L (.range m) (X (.range n) i) (.image 1)) 𝒰 (𝓝 ℓ) := fun m l => let ⟨r, p, t⟩ := x.len
    ⟨c ^ m * r, mul_pos (pow_pos last.pos m) p, by
      simpa [Rule.step_type _ (v _)] using Tendsto.add (last.word (last.start le_rfl) le_rfl (List.nodup_range (n := m)) (by simp; omega)).len (t.const_mul (c ^ m : ℝ))⟩
  choose _ Z _ type using fun i => (R'' i).exists_word (v i) (.range n)
  have same {T U} (m : Made T U) (sub : T ⊆ letters {z | z.1 ∈ ({1, 2} : Set _)}) : share (along 𝒰 (Y · |>.comap j)) U = share (along 𝒰 (Z · |>.comap j)) U := by
    obtain ⟨_, pos, len⟩ := len n le_rfl
    rw [share_along j Y, share_along j Z]
    refine share_alike (X := Z) (Y := Y) (T := L.main ((Equiv.swap 0 2).toEmbedding.trans π)) (by simpa [← type] using len) pos (m.named (j := j) fun g i k b => ?_) fun p term => ?_
    · replace i := sub i
      rw [h.tag]
      obtain _ | _ | ⟨_, c, _⟩ := g <;> simp [ite_eq_iff, FreeRing.of_injective.eq_iff] at i ⊢
      exact fun _ e => ⟨Equiv.swap 0 2 c, by rcases i with rfl | rfl <;> decide, by simpa⟩
    have := (x.peeling n).same (h.first.peeling n) agree L.arrows_main term
    simp only [Rule.step_type _ (v _), eq, type] at this ⊢
    exact this.trans (h.alike le_rfl latest _)
  refine ⟨fun _ _ U y m k b => ?_, fun l lt u d p q => ?_⟩
  · have a := made_mono m inter_subset_right; have c := made_side (polys_mono inter_subset_right k) b
    have all {T : Set (Gen K J ℕ (Fin 3 × I))} {P} : T ∩ letters P ⊆ T ∩ letters univ := inter_subset_inter_right _ (by rintro (_ | _ | _) - <;> trivial)
    rw [same a le_rfl, same c le_rfl, same (a.inf c) le_rfl, h.generic.some.isFree h.tag v (x.withLetters _ · |>.word) len
      (fun m l => ⟨_, h.cont, last.regular v h.mem l⟩) type (made_mono m all) (polys_mono all k)]
  have e (k) : rank (along 𝒰 (Y · |>.comap j)) (Orders.terms o u d l (1, ·) (2, ·) k) = rank (along 𝒰 (Z · |>.comap j)) (Orders.terms o u d l (1, ·) (2, ·) k) :=
    same (made_side (terms_mem p q (by rintro (c | j | x) m; exacts [trivial, trivial, m.2]) (by simp) k) true) le_rfl
  have t (a) := (tendsto_share (along 𝒰 (Z · |>.comap j)) (·.X.im a)).comp (tendsto_map (x := 𝒰.toFilter))
  have key : Orders.piece (rank (along 𝒰 (Z · |>.comap j))) o u d l (2, ·) ≤ Orders.piece (rank (along 𝒰 (Z · |>.comap j))) o u d l (1, ·) :=
    le_of_tendsto_of_tendsto' ((t _).sub (t _)) ((t _).sub (t _)) fun i => by
      simp only [Function.comp_apply, ← sub_div]
      exact div_le_div_of_nonneg_right (by simpa only [← type, Orders.piece, Ops.type_image, ← Ops.act_comap] using!
        ((R'' i).dominates (alike i l) h.tag (v i) (x.withLetters ..) lt).2 p q) (Mod.len_nonneg _)
  have := sum_terms (o := o) (x := (1, ·)) (x' := (2, ·)) (rank (along 𝒰 (Y · |>.comap j))) 1 u d l
  simp only [e, sum_terms] at this
  linarith

end Settled

theorem latest_of_step {𝓕 : Filter α} (h : ∀ 𝒰 : Ultrafilter α, 𝒰 ≤ 𝓕 → ∃ 𝓖, Settled Φ L R' R'' π j o 𝒰 c C X own n 𝓖)
    (step : ∀ m < n, Earlier L R' R'' X m n 𝓕 → Latest L R' R'' X m n 𝓕) : ∀ m < n, Latest L R' R'' X m n 𝓕 := fun m => by
  induction m using Nat.strong_induction_on with | _ m ih => ?_
  exact fun lt => step m lt fun y => (tendsto_iff_ultrafilter ..).2 fun 𝒰 le =>
    let ⟨_, h⟩ := h 𝒰 le; h.next lt (h.alike lt.le fun k l y => Tendsto.mono_left (ih k l (l.trans lt) y) le) y

end FormsAsCovers.Summit.Far.Words

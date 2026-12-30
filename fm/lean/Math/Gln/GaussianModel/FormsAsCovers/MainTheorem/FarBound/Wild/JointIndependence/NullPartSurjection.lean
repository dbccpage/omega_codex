import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.JointIndependence.PassiveParts

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Orders GaussianFoundations.Laurent Set
open FreeRing (of)

variable {G A B K J I : Type} {V V' : Values} {L : Layout G A B} {R R' : Rule A B} {m n : ℕ} {l : List ℕ} {X : Ops G V} {Y : Ops G V'} {π : Fin 3 ↪ B}

theorem Onto.piece_le (h : Onto univ 0 X.type Y.type) (u a) : Y.type (.image u) - Y.type (.image (u * a)) ≤ X.type (.image u) - X.type (.image (u * a)) := by
  have e {V} (X : Ops G V) : X.type ((System.image 1).inf (.image (u * a)) u) = X.type (.image 1) + X.type (.image (u * a)) - X.type (.image u) := by
    simp only [Ops.type, Ops.solved_inf, dim_inf_comap, Ops.solved_image, map_one, Module.End.one_eq_id, LinearMap.range_id, Submodule.map_top, map_mul]
    rw [sup_eq_left.2 (show (X.act u * X.act a).range ≤ _ from LinearMap.range_comp_le_range ..)]
  have := h ((System.image 1).inf (.image (u * a)) u)
  rw [System.subst_univ, e, e] at this; linarith

theorem Rule.onto_exact (R : Rule A B) {Y Z : Ops G V} (x : L.Valid X) (y : L.Valid Y) (z : L.Valid Z) {f g} (a : X.IsHom Y univ f) (b : Y.IsHom Z univ g)
    (e : Function.Exact f g) (o : Function.Surjective g) (l) : Onto univ (R.type L l Z (.image 1)) (R.type L l X) (R.type L l Y) := by
  have key {W : Fin 3 → Ops G V} (v : ∀ i, L.Valid (W i)) {f g} (a : (W 0).IsHom (W 1) univ f) (b : (W 1).IsHom (W 2) univ g) (e : Function.Exact f g) (o : Function.Surjective g) :
      Onto univ (R.type L l (W 2) (.image 1)) (R.type L l (W 0)) (R.type L l (W 1)) := by
    obtain ⟨s, h⟩ := R.exists_runs l W v
    simp only [h.type_eq (v _), Ops.type_one]
    refine (h.isHom (v _) (v _) a).onto.weaken (le_of_eq ?_)
    simpa [LinearMap.range_eq_top.2 (s.onto b.mono o), (s.exact a.mono b.mono e o).linearMap_ker_eq] using (Mod.dim_map (s.map 1 2 g) ⊤).symm
  exact key (W := ![X, Y, Z]) (Fin.cases x (Fin.cases y (Fin.cases z nofun))) a b e o

theorem Layout.IsType.add {t t'} (h : L.IsType t) (k : L.IsType t') : L.IsType (t + t') := by
  obtain ⟨⟨⟨_, P⟩, v, rfl⟩, ⟨_, Q⟩, w, rfl⟩ := And.intro h k
  obtain ⟨_, X, Y, -, x, y, -⟩ := P.exists_hom Q (η := P.space.len) fun p => le_add_of_nonneg_of_le (Q.space.dim_nonneg _) (P.space.dim_le _)
  have u : ∀ b, L.Valid (cond b X Y) := Bool.rec (w.like y) (v.like x)
  exact ⟨⟨_, .pi (cond · X Y)⟩, fun m g n a => LinearMap.ext fun z => funext fun b => congr($((u b m g n a).eq) (z b)), by simp [Ops.type_pi, x.type, y.type]⟩

variable (L m) in
def Layout.actOn (b : B) : Set G := {g | L.tag m g = 1 ∨ L.tag m g = of b}

variable (L π) in
def Layout.main : Set G := {g | ∀ m b, L.tag m g = of b → ∃ c ≠ 2, π c = b}

variable (L π) in
def Layout.HasCompatibleIndexing (j : Gen K J ℕ (Fin 3 × I) → G) : Prop :=
  ∀ m g, L.tag m (j g) = Sum.elim (fun _ : K => 1) (Sum.elim (fun _ : J => 1) fun z : ℕ × Fin 3 × I => if z.1 = m then of (π z.2.1) else 1) g

theorem Layout.arrows_main (l) : L.arrows l ⊆ L.main π := by
  rintro _ ⟨_, -, _, rfl⟩ m b e
  rw [L.tag_arrow] at e; split_ifs at e <;> simp at e

variable {j : Gen K J ℕ (Fin 3 × I) → G}

theorem Layout.HasCompatibleIndexing.isWord [OpField K] (tag : L.HasCompatibleIndexing π j) (h : Rule.Obeys l L X Y) (w : IsWord (X.comap j).act) : IsWord (Y.comap j).act := by
  unfold HasCompatibleIndexing at tag
  obtain ⟨⟨c, e⟩, x, y, z⟩ := w
  have const (a : K) : of (j (.inl a)) ∈ polys {g | ∀ m ∈ l, L.tag m g = 1} := of_mem fun m _ => tag ..
  simp only [Ops.act_of] at e x y z
  refine ⟨⟨.mk' ⟨⟨fun a => Y.op (j (.inl a)), by simpa [sub_eq_zero, e] using h.zero (sub_mem (const 1) (one_mem _))⟩,
    fun a b => by simpa [sub_eq_zero, e] using h.zero (sub_mem (const (a * b)) (mul_mem (const a) (const b)))⟩
    fun a b => by simpa [sub_eq_zero, e] using h.zero (sub_mem (const (a + b)) (add_mem (const a) (const b))), fun _ => Ops.act_of ..⟩, ?_, ?_, ?_⟩ <;> simp only [Ops.act_of]
  exacts [fun _ _ => h.comm (by simp [tag]) (x ..), fun _ _ => h.comm (by simp [tag]) (y ..), fun n => h.comm (fun m _ => by obtain n | n := n.ne_or_ne m <;> simp [tag, n]) (z n)]

variable [Fintype B]

variable (R L m X) in
structure Rule.Cuts (Y : B → Σ V, Ops G V) : Prop where
  valid (b : B) : L.Valid (Y b).2
  zero (b : B) ⦃a : FreeRing G⦄ : a ∈ polys {g | L.tag m g ≠ 0} → X.act a = 0 → (Y b).2.act a = 0
  sum (p : System G) : R.type L [m] X p = ∑ b, (Y b).2.type (p.subst (keep (L.actOn m b)))

variable (R R' L π) in
def Rule.Raises : Prop := ∀ m ⦃V⦄ ⦃X : Ops G V⦄, L.Valid X →
  ∃ Y Z, R.Cuts L m X Y ∧ R'.Cuts L m X Z ∧ (∀ c ≠ 2, (Y (π c)).2.type = (Z (π c)).2.type) ∧ Onto univ 0 (Y (π 2)).2.type (Y (π 0)).2.type

theorem Rule.agrees (h : ∀ ⦃V⦄ ⦃X : Ops G V⦄, L.Valid X → ∃ Y Z, R.Cuts L m X Y ∧ R'.Cuts L m X Z ∧ ∀ c ≠ 2, (Y (π c)).2.type = (Z (π c)).2.type) :
    R.Agrees L (L.main π) m R' := fun _ X v p => by
  obtain ⟨Y, Z, y, z, same⟩ := h v
  simp only [y.sum, z.sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨c, n, rfl⟩ | no := em (∃ c ≠ 2, π c = b)
  · rw [same c n]
  rw [p.subst_subst (φ := keep (L.main π)) (χ := (keep (L.actOn m b)).comp (keep (L.main π ∩ L.passive m)))]
  · exact add_comm ..
  intro g
  by_cases i : g ∈ L.main π <;> by_cases k : g ∈ L.passive m <;> simp [keep, i, k]
  exact (·.elim k (no <| i m b ·))

theorem Rule.Raises.agrees (h : R.Raises L R' π) : R.Agrees L (L.main π) m R' := Rule.agrees fun _ _ v => let ⟨Y, Z, y, z, e, _⟩ := h m v; ⟨Y, Z, y, z, e⟩

variable (X j) in
structure Ops.HaveSameLetters [OpField K] (o : I) : Prop where
  word : IsWord (X.comap j).act
  same (m : ℕ) (c : Fin 3) (a : I) : X.op (j (.inr (.inr (m, c, a)))) = X.op (j (.inr (.inr (m, 0, a))))
  idem (m : ℕ) (c : Fin 3) : IsIdempotentElem (X.op (j (.inr (.inr (m, c, o)))))

theorem Rule.dominates [OpField K] {o c₂ c₀ T} (h : ∀ ⦃V⦄ ⦃X : Ops G V⦄, L.Valid X → ∃ Y, R.Cuts L m X Y ∧ Onto univ 0 (Y (π c₂)).2.type (Y (π c₀)).2.type)
    (tag : L.HasCompatibleIndexing π j) (v : L.Valid X) (x : X.HaveSameLetters j o) (lt : m < n) : letI r (y) := R.type L (.range n) X (.image (FreeRing.map j y))
    (∀ c, letI e := of (.inr (.inr (m, c, o))); r (e * e - e) = 0) ∧ Dominates r o (others K J m T) m (c₂, ·) (c₀, ·) := by
  unfold Layout.HasCompatibleIndexing at tag
  obtain ⟨k, rfl⟩ := exists_add_of_le (Nat.succ_le_of_lt lt)
  obtain ⟨_, W, w, first⟩ := R.exists_obeys v (.range m)
  obtain ⟨Y, y, onto⟩ := h w.valid
  choose _ Z z last using fun b => R.exists_obeys (y.valid b) (.range' (m + 1) k)
  have t (b) := (y.valid b).isType
  have sum (a) : R.type L (.range (m + 1 + k)) X (.image a) = ∑ b, (Z b).type (.image (keep (L.actOn m b) a)) := by
    have this {s : Finset B} (ne : s.Nonempty) : letI u := ∑ b ∈ s, fun p : System G => (Y b).2.type (p.subst (keep (L.actOn m b)))
        L.IsType u ∧ R.step L (.range' (m + 1) k) u (.image a) = ∑ b ∈ s, (Z b).type (.image (keep (L.actOn m b) a)) := by
      have e (b) : R.step L (.range' (m + 1) k) ((Y b).2.type <| ·.subst (keep (L.actOn m b))) (.image a) = (Z b).type (.image (keep (L.actOn m b) a)) := by
        rw [(t b).step_mask R fun _ i => .inl (L.arrows_passive (by simp) i), R.step_type (y.valid b), last, System.image_subst]
      induction ne using Finset.Nonempty.cons_induction with
      | singleton b => simp only [Finset.sum_singleton]; exact ⟨(t b).mask _, e b⟩
      | cons b _ _ _ i => simp only [Finset.sum_cons]; exact ⟨((t b).mask _).add i.1, by rw [((t b).mask _).step_add R i.1, Pi.add_apply, e, i.2]⟩
    rw [← (this ⟨π 0, Finset.mem_univ _⟩).2, Finset.sum_fn, ← funext y.sum, ← R.step_type w.valid, ← w.valid.isType.step_append, first, ← R.step_type v, ← R.step_type v,
      ← v.isType.step_append, ← List.append_assoc, ← List.range_succ, range_append]
  have zero (b) {a} (i : a ∈ polys (range fun z => j (.inr (.inr (m, z))))) (e : X.act a = 0) : (Z b).act a = 0 := by
    refine (z b).zero (polys_mono ?_ i) (y.zero b (polys_mono ?_ i) (w.zero (polys_mono ?_ i) e)) <;> rintro _ ⟨_, rfl⟩ <;> simp [tag] <;> omega
  have acts (c a b) : j (.inr (.inr (m, c, a))) ∈ L.actOn m b ↔ π c = b := by simp [Layout.actOn, tag, FreeRing.of_injective.eq_iff]
  have mem (z) := of_mem (mem_range_self (f := fun z => j (.inr (.inr (m, z)))) z)
  simp only [Nat.succ_eq_add_one, sum]
  refine ⟨fun c => Finset.sum_eq_zero fun b _ => ?_, fun u d p q => ?_⟩
  · have := zero b (sub_mem (mul_mem (mem (c, o)) (mem (c, o))) (mem (c, o))) (by simp [(x.idem m c).eq])
    rw [Ops.type_image, show (Z b).act _ = 0 by by_cases e : π c = b; exacts [by simpa [keep, acts, e] using this, by simp [keep, acts, e]]]; simp
  have kept (c) {f} (i : f ∈ natural I (others K J m T)) : (Z (π c)).act (keep (L.actOn m (π c)) (FreeRing.map j (Orders.subst m (c, ·) f))) =
      (Z (π c)).act (FreeRing.map j (Orders.subst m (0, ·) f)) := by
    simp only [← RingHom.comp_apply]
    refine hom_congr i ?_
    rintro (a | g) i
    · simpa [Orders.subst, keep, acts, sub_eq_zero] using zero (π c) (sub_mem (mem (c, a)) (mem (0, a))) (by simp [x.same m c])
    have : j g ∈ L.actOn m (π c) := .inl (by rw [tag]; obtain _ | _ | _ := g; exacts [rfl, rfl, ite_eq_right i.1])
    simp [Orders.subst, keep, this]
  simp only [Orders.piece, ← Finset.sum_sub_distrib]
  rw [Fintype.sum_eq_single (π c₀), Fintype.sum_eq_single (π c₂)]
  · replace onto := (t _).onto R (t _) (l := .range' (m + 1) k) (subset_univ _) onto
    simp only [mul_zero, R.step_type (y.valid _), ← last] at onto
    have := onto.piece_le (FreeRing.map j (Orders.subst m (0, ·) u)) (FreeRing.map j (Orders.subst m (0, ·) (1 - d * of (.inl o))))
    simpa only [Ops.type_image, kept _ p, kept _ (mul_mem p (sub_mem (one_mem _) (mul_mem q (of_mem' (.inl o))))), ← map_mul] using this
  all_goals exact fun b n => by simp [Orders.subst, keep, acts, n.symm]

end FormsAsCovers.Summit.Far.Words

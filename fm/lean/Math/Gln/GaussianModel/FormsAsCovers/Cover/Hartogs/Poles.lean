import Gln.GaussianModel.FormsAsCovers.Cover.Hartogs.MatrixMonomials

noncomputable section

namespace FormsAsCovers.Cover.Hartogs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Grand.Theta
open Grand (link rel_link link_mem)

variable {L : Lin} {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν]

def glue (f : L.Sub (Unit ⊕ Unit)) (K S S' : L.Sub Unit) : L.Sub (Unit ⊕ Unit) := f ⊓ S.pow _ ⊔ S'.prod K

variable [World L] {a b f x : L.Sub (Unit ⊕ Unit)} {K S S' Y : L.Sub Unit} {D D' : L.Div} {n : ℕ}

def poles (D : L.Div) (a : L.Sub (Unit ⊕ Unit)) : ℝ := -deg (Sum.elim (fun _ => 0) fun _ => D) a

theorem poles_eq : poles D a = twistHt (-D) a := by simp [poles, twistHt]

theorem deg_span {X : L.Sub ι} {Y : L.Sub κ} {f : Mat (ι ⊕ κ) μ} {g : Mat (ι ⊕ κ) ν} {A B C W V} (x : Bdl X) (y : Bdl Y) (i : f.Integral (Sum.elim A B) fun _ => D)
    (j : g.Integral (Sum.elim A B) C) (pos : 0 ≤ ddeg D) (inj : ∀ u ∈ X.prod Y, f.app u = 0 → g.app u = 0 → u = 0) (e : (X.prod Y ⊓ ker f).map g = W)
    (l : (X.prod Y).map f ≤ V) : deg A X + deg B Y ≤ deg C W + rk V * ddeg D := by
  have p := Bdl.prod x y
  have h := deg_exact i p
  have k := deg_le_map j (X := X.prod Y ⊓ ker f) (by in_class) fun u m => inj u m.1 (by simpa using (mem_inf.1 m).2)
  grw [deg_prod _ _ x y, deg_const, k, e, rk_mono l] at h
  linarith [ht_nonneg (Bdl.map (f := f) p)]

theorem deg_relComp (A C : L.Div) (x : Bdl a) (y : Bdl b) (pos : 0 ≤ ddeg D) (one : ∀ v, a.Rel 0 v → v = 0) (l : ∀ u v, a.Rel u v → v ∈ Y) (l' : ∀ u v, b.Rel u v → u ∈ Y) :
    deg (Sum.elim (fun _ => A) fun _ => D) a + deg (Sum.elim (fun _ => D) fun _ => C) b ≤ deg (Sum.elim (fun _ => A) fun _ => C) (b.relComp a) + rk Y * ddeg D := by
  refine deg_span (f := .pull (.inl ∘ .inr) - .pull (.inr ∘ .inl)) (g := .pull (Sum.map .inl .inr)) x y (.sub (.pull fun _ => le_rfl) (.pull fun _ => le_rfl))
    (.pull (by simp)) pos (fun u m e e' => ?_) (rel_ext fun p r => ?_) ?_
  · obtain ⟨z, z'⟩ : (∀ i, u (.inl (.inl i)) = 0) ∧ ∀ i, u (.inr (.inr i)) = 0 := by simpa [funext_iff] using e'
    have o : ∀ i, u (.inl (.inr i)) = 0 := congrFun (one _ (by simpa only [z, Pi.zero_def] using mem_iff_rel.1 (mem_prod.1 m).1))
    simpa [funext_iff, z, z', o] using e
  · rw [rel_relComp, Lin.Sub.Rel, mem_map]
    refine ⟨fun ⟨u, m, e⟩ => ?_, fun ⟨q, s, t⟩ => ⟨Sum.elim (Sum.elim p q) (Sum.elim q r), mem_inf.2 ⟨mem_prod.2 ⟨s, t⟩, by simp [funext_iff]⟩, by ext (i | i) <;> simp⟩⟩
    obtain ⟨m, k⟩ := mem_inf.1 m
    replace k : ∀ i, u (.inl (.inr i)) = u (.inr (.inl i)) := by simpa [funext_iff, sub_eq_zero] using k
    obtain ⟨z, z'⟩ : (∀ i, u (.inl (.inl i)) = p i) ∧ ∀ i, u (.inr (.inr i)) = r i := by simpa [funext_iff] using e
    exact ⟨fun i => u (.inr (.inl i)), by simpa only [z, k] using mem_iff_rel.1 (mem_prod.1 m).1, by simpa only [z'] using mem_iff_rel.1 (mem_prod.1 m).2⟩
  · intro _ n
    obtain ⟨u, m, rfl⟩ := mem_map.1 n
    convert sub_mem (l _ _ (mem_iff_rel.1 (mem_prod.1 m).1)) (l' _ _ (mem_iff_rel.1 (mem_prod.1 m).2)) using 1; ext; simp

theorem poles_relComp (x : Bdl a) (y : Bdl b) (p : IsMatrix a) (q : IsMatrix b) (pos : 0 ≤ D) : poles (D' + D) (b.relComp a) ≤ poles D' b + poles D a := by
  have := deg_relComp (Y := ⊤) 0 (D' + D) x y (divisor_degree_nonneg pos) (isMatrix_iff.1 p).2 (by simp) (by simp)
  rw [deg_elim D, q.rk_eq, sub_add_cancel_right, ← poles_eq, rk_top] at this
  simp only [poles] at *; linarith

theorem poles_relAdd (x : Bdl a) (y : Bdl b) (p : IsMatrix a) : poles D (relAdd a b) ≤ poles D a + poles D b := by
  suffices _ + _ ≤ deg (Sum.elim (fun _ => 0) fun _ => D) (relAdd a b) + rk (⊤ : L.Sub Unit) * ddeg (0 : L.Div) by
    rw [poles, poles, poles, ← neg_add, neg_le_neg_iff]; exact this.trans (by simp)
  refine deg_span (f := .pull (.inl ∘ .inl) - .pull (.inr ∘ .inl)) (g := .pair (.pull (.inl ∘ .inl)) (.pull (.inl ∘ .inr) + .pull (.inr ∘ .inr))) x y
    (.sub (.pull fun _ => le_rfl) (.pull fun _ => le_rfl)) (.pair (.pull fun _ => le_rfl) (.add (.pull fun _ => le_rfl) (.pull fun _ => le_rfl))) (by simp)
    (fun u m e e' => ?_) (rel_ext fun p r => ?_) le_top
  · obtain ⟨z, z'⟩ : (∀ i, u (.inl (.inl i)) = 0) ∧ ∀ i, u (.inl (.inr i)) + u (.inr (.inr i)) = 0 := by simpa [funext_iff] using e'
    have o : ∀ i, u (.inl (.inr i)) = 0 := congrFun ((isMatrix_iff.1 p).2 _ (by simpa only [z, Pi.zero_def] using mem_iff_rel.1 (mem_prod.1 m).1))
    simp only [o, zero_add] at z'
    simpa [funext_iff, z, z', o] using e
  rw [rel_relAdd, Lin.Sub.Rel, mem_map]
  refine ⟨fun ⟨u, m, e⟩ => ?_, fun ⟨v, w, s, t, e⟩ => ⟨Sum.elim (Sum.elim p v) (Sum.elim p w), mem_inf.2 ⟨mem_prod.2 ⟨s, t⟩, by simp [funext_iff]⟩, by ext (i | i) <;> simp [← e]⟩⟩
  obtain ⟨m, k⟩ := mem_inf.1 m
  replace k : ∀ i, u (.inl (.inl i)) = u (.inr (.inl i)) := by simpa [funext_iff, sub_eq_zero] using k
  obtain ⟨z, z'⟩ : (∀ i, u (.inl (.inl i)) = p i) ∧ ∀ i, u (.inl (.inr i)) + u (.inr (.inr i)) = r i := by simpa [funext_iff] using e
  exact ⟨fun i => u (.inl (.inr i)), fun i => u (.inr (.inr i)), by simpa only [z] using mem_iff_rel.1 (mem_prod.1 m).1,
    by simpa only [z, ← k] using mem_iff_rel.1 (mem_prod.1 m).2, funext z'⟩

theorem poles_anti (l : D ≤ D') : poles D' a ≤ poles D a := neg_le_neg (deg_mono (by simpa) a)

theorem Poly.bundle_of_polynomial (h : Poly Neutral x n a) (b : Bdl x) : Bdl a := h.mem neutral_class_le_bdl fun g => (subbundle_perm_iff g).2 b

theorem Poly.poles_le (h : Poly Neutral x n a) (b : Bdl x) (m : IsMatrix x) (pos : 0 ≤ D) : poles (n • D) a ≤ n * poles D x := by
  induction h with
  | const h => simp [poles_eq, h.2]
  | copy g => simp [poles_eq, twistHt_perm g b]
  | mul p q h k => grw [add_nsmul, poles_relComp (q.bundle_of_polynomial b) (p.bundle_of_polynomial b) (q.isMatrix m) (p.isMatrix m) (nsmul_nonneg pos _), h, k]; simp [add_mul]
  | @add i j _ _ p q h k =>
    grw [poles_relAdd (p.bundle_of_polynomial b) (q.bundle_of_polynomial b) (p.isMatrix m), Nat.cast_add, add_mul, ← h, ← k]
    exact add_le_add (poles_anti (nsmul_le_nsmul_left pos (by simp))) (poles_anti (nsmul_le_nsmul_left pos (by simp)))

theorem ht_graph_le (x : Bdl a) (y : Bdl b) (m : IsMatrix a) (l : b ≤ a) (pos : 0 ≤ D) : ht a - ht b - ddeg D * (rk a - rk b) ≤ poles D a := by
  have h := vol_sub_le_of_le (D := Sum.elim (fun _ => 0) fun _ => D) (V := D) (by simpa) l
  have k := deg_le_fst 0 D y
  have r := rk_map_fst_add (R := b)
  rw [show b.comap .inr = ⊥ from eq_bot_mono (by gcongr) m.2, rk_bot, add_zero] at r
  simp only [r, poles, deg, map_zero] at *; linarith

theorem ht_ker_le (k : Bdl K) (s : Bdl S) (y : Bdl Y) (c : IsCompl K S) (l : K ≤ Y) (pos : 0 ≤ D) : ht K - ht Y - ddeg D * (rk Y - rk K) ≤ poles D (proj K S) := by
  have p : Bdl (proj K S) := link_mem k (Class.top _) s
  have q : Bdl (proj K S ⊓ Y.comap .fst) := by in_class
  have a := deg_fibre (Mat.Integral.fst (D := fun _ : Unit => (0 : L.Div)) (E := fun _ : Unit => D)) p y
  have b := deg_exact (Mat.Integral.snd (D := fun _ : Unit => (0 : L.Div)) (E := fun _ : Unit => D)) q
  have e : proj K S ⊓ Y.comap .fst ⊓ ker .snd = K.prod ⊥ := rel_ext fun u v => by
    have : (ker .snd : L.Sub (Unit ⊕ Unit)).Rel u v ↔ v = 0 := by simp [Lin.Sub.Rel]
    simp +contextual only [rel_inf, rel_link, this, rel_prod, mem_bot, and_congr_left_iff]
    simpa using fun _ => @l u
  have r : rk ((proj K S ⊓ Y.comap .fst).map .snd) ≤ rk (Y ⊓ S) := rk_mono fun v m => by
    obtain ⟨u, ⟨s, k⟩, y⟩ : ∃ u, (v ∈ S ∧ u - v ∈ K) ∧ u ∈ Y := by simpa using mem_map_snd.1 m
    exact mem_inf.2 ⟨by simpa using sub_mem y (l k), s⟩
  have t := rk_sup_add_inf Y S
  rw [eq_top_mono (sup_le_sup_right l S) c.sup_eq_top, rk_top, ← (isCompl_iff_rk.1 c).2] at t
  rw [(isMatrix_proj c).1, top_sup_eq] at a
  grw [e, deg_prod _ _ k (Class.bot _), deg_bot, deg_const D, r, show rk (Y ⊓ S) = rk Y - rk K by linarith] at b
  · simp only [deg_const, map_zero, ht_top, poles] at *; linarith [ht_nonneg (Bdl.map (f := .snd) q)]
  · exact divisor_degree_nonneg pos

theorem ht_glue (b : Bdl f) (m : IsMatrix f) (k : Bdl K) (s : Neutral S) (s' : Neutral S') (i : Indep f S) (pos : 0 ≤ D) :
    ht (glue f K S S') ≤ poles D (proj K S) + rk S * (poles D f + ddeg D) := by
  have p : Bdl (proj K S) := link_mem k (Class.top _) s.1
  have q : Bdl (f ⊓ S.pow _) := Bdl.inf b (Class.pow _ s.1)
  have h := deg_relComp (Y := S) 0 0 q (Class.relSymm _ p) (divisor_degree_nonneg pos) (fun v r => (isMatrix_iff.1 m).2 v (rel_inf.1 r).1) (by simp) (by simp +contextual)
  have e : glue f K S S' = (proj K S).relSymm.relComp (f ⊓ S.pow _) ⊔ S'.prod ⊥ := by
    have l {A B : L.Sub (Unit ⊕ Unit)} {u v u' v'} (a : A.Rel u v) (b : B.Rel u' v') : (A ⊔ B).Rel (u + u') (v + v') :=
      (rel_le_iff.1 le_sup_left _ _ a).add (rel_le_iff.1 le_sup_right _ _ b)
    refine le_antisymm (sup_le (le_sup_of_le_left ?_) ?_) (sup_le ?_ (le_sup_of_le_right ?_)) <;> refine rel_le_iff.2 fun u v r => ?_
    · exact rel_relComp.2 ⟨v, r, by simp_all⟩
    · rw [← zero_add u, ← add_zero v]; exact l (rel_relComp.2 ⟨0, .zero, by simp_all⟩) (by simp_all)
    · obtain ⟨w, r, t⟩ := rel_relComp.1 r
      rw [← add_zero u, ← add_sub_cancel w v]; exact l r (rel_prod.2 ⟨zero_mem _, (rel_link.1 (rel_relSymm.1 t)).2⟩)
    · simp_all
  have r : poles D (f ⊓ S.pow _) = rk S * poles D f := by rw [poles_eq, poles_eq, twistHt_inf_pow b s i]
  rw [deg_relSymm _ _ p, deg_elim 0 0] at h
  grw [e, ht_sup_neutral (Class.relComp _ (Class.relSymm _ p) q) (Class.prod _ s' (Class.bot _)), mul_add, ← r]
  simp only [poles, sub_self, twistHt_zero, map_zero] at h ⊢; linarith

end FormsAsCovers.Cover.Hartogs

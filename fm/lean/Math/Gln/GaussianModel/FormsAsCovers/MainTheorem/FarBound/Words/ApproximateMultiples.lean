import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Exactness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.HallEmbedding

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Function Orders

variable {G A B : Type} {V V' : Values} {S T : Set G} {l : List ℕ} {η δ r : ℝ} {L : Layout G A B} {X : Ops G V} {Y : Ops G V'} {t t' t'' : System G → ℝ}

variable (S) in
def keep : FreeRing G →+* FreeRing G := FreeRing.lift (S.indicator .of)

theorem keep_mem (y) : keep S y ∈ polys S :=
  polys_le (P := (polys S).comap (keep S)) (fun g _ => by by_cases m : g ∈ S <;> simp [keep, m, of_mem]) (mem_polys y)

theorem keep_eq {y} (m : y ∈ polys S) : keep S y = y := hom_congr (g := .id _) m fun g i => by simp [keep, i]

theorem Ops.act_mask (X : Ops G V) (y) : (X.mask S).act y = X.act (keep S y) :=
  hom_congr (g := X.act.comp (keep S)) (mem_polys y) fun g _ => by by_cases m : g ∈ S <;> simp [keep, m]

theorem Ops.type_mask (X : Ops G V) (p) : (X.mask S).type p = X.type (p.subst (keep S)) := by simp only [type, solved, row, act_mask]

variable (S η t t') in
def Onto : Prop := ∀ p : System G, t' (.image 1) - t' (p.subst (keep S)) ≤ t (.image 1) - t (p.subst (keep S)) + η

namespace Onto

theorem refl : Onto S 0 t t := by simp [Onto]
theorem trans (h : Onto S η t t') (k : Onto S δ t' t'') : Onto S (η + δ) t t'' := fun p => by linarith [h p, k p]
theorem weaken (h : Onto S η t t') (l : η ≤ δ) : Onto S δ t t' := fun p => by linarith [h p]

theorem smul (h : Onto S η t t') (p : 0 ≤ r) : Onto S (r * η) (r • t) (r • t') := fun f => by
  simpa [mul_add, mul_sub] using mul_le_mul_of_nonneg_left (h f) p

theorem mono (h : Onto S η t t') (l : T ⊆ S) : Onto T η t t' := fun p => by
  simpa only [System.subst, keep_eq (polys_mono l (keep_mem _))] using h (p.subst (keep T))

theorem corank_le (h : Onto S η t t') {y} (m : y ∈ polys S) : t' (.image 1) - t' (.image y) ≤ t (.image 1) - t (.image y) + η := by
  have : (System.image y).subst (keep S) = .image y := congrArg₂ System.mk (funext fun _ => keep_eq m) (Subsingleton.elim ..)
  exact this ▸ h _

theorem rank_le (h : Onto S η X.type Y.type) {y} (m : y ∈ polys S) : Y.type (.image y) ≤ X.type (.image y) + η := by
  have e {V} (X : Ops G V) : X.type (.image 1) - X.type ((System.inf (.image 1) (.image 0) y).subst (keep S)) = X.type (.image y) := by
    rw [← X.type_mask, X.type_one, Ops.type, Ops.solved_inf, X.type_image, ← Submodule.map_top, Mod.dim_map, X.act_mask y, keep_eq m]
    simp [Module.End.one_eq_id]
  simpa only [e] using h (.inf (.image 1) (.image 0) y)

end Onto

theorem Ops.IsHom.onto {Y : Ops G V} {f} (h : X.IsHom Y S f) : Onto S (Y.space.len - Y.space.dim f.range) X.type Y.type := fun p => by
  have k : (X.mask S).IsHom (Y.mask S) .univ f := fun g _ v => by by_cases m : g ∈ S <;> simp [m, h g]
  have a := Y.space.dim_mono (k.solved_le p)
  have b := X.space.dim_mono (inf_le_inf_right f.ker (le_top (a := (X.mask S).solved p)))
  rw [← X.type_mask, ← Y.type_mask, X.type_one, Y.type_one, ← Submodule.map_top, Mod.dim_map, Mod.dim_top, type, type]
  linarith [Mod.dim_map f ((X.mask S).solved p)]

namespace Rule

variable (R : Rule A B)

theorem type_mask (v : L.Valid X) (sub : L.arrows l ⊆ S) (p) : R.type L l (X.mask S) p = R.type L l X (p.subst (keep S)) := by
  obtain ⟨s, h⟩ := R.exists_runs l (fun _ : Unit => X) fun _ => v
  rw [← (h.word () (v.mask S) fun g m => Set.indicator_of_mem (sub m) _).2, h.type_eq (i := ()) v, ← Ops.type_mask]
  exact congrArg (Ops.type ⟨_, ·⟩ p) (funext fun g => by by_cases m : g ∈ S <;> simp [m])

theorem onto (v : L.Valid X) (w : L.Valid Y) (sub : L.arrows l ⊆ S) (pos : 0 < r) (h : Onto S η (r • X.type) Y.type) :
    Onto S (R.C ^ l.length * η) (r • R.type L l X) (R.type L l Y) := fun p => by
  obtain ⟨_, Z, z⟩ := (X.mask S).exists_scale pos.le
  obtain ⟨U, X', Y', f, x, y, hom, small⟩ := Z.exists_hom (Y.mask S) (η := r * X.space.len - Y.space.len + η) fun p => by
    have := h p
    simp only [z.type, Pi.smul_apply, Ops.type_mask, Ops.type_one, smul_eq_mul] at this ⊢
    linarith
  have v' := ((v.mask S).like z).like x
  have w' := (w.mask S).like y
  have k : Y'.Stable f.range := Submodule.map_top f ▸ Ops.Stable.top.map hom
  have key {W : Fin 3 → Ops G U} (v : ∀ i, L.Valid (W i)) {f g} (a : (W 0).IsHom (W 1) .univ f) (b : (W 1).IsHom (W 2) .univ g) (e : Exact f g) (o : Surjective g) :
      Onto .univ (R.C ^ l.length * (W 2).space.len) (R.type L l (W 0)) (R.type L l (W 1)) := by
    obtain ⟨s, h⟩ := R.exists_runs l W v
    refine Onto.weaken ?_ (R.type_le (L := L) l)
    simp only [h.type_eq (v _), Ops.type_one]
    refine (h.isHom (v _) (v _) a).onto.weaken (le_of_eq ?_)
    simpa [LinearMap.range_eq_top.2 (s.onto b.mono o), (s.exact a.mono b.mono e o).linearMap_ker_eq] using (Mod.dim_map (s.map 1 2 g) ⊤).symm
  have len : k.quot.space.len ≤ η := by
    have a := Mod.dim_map (A := Y'.space) (B := k.quot.space) f.range.mkQ ⊤
    have b := Mod.dim_map f ⊤
    simp only [Submodule.map_top, Submodule.range_mkQ, Mod.dim_top, top_inf_eq, Submodule.ker_mkQ] at a b
    linarith [x.len, y.len, z.len, k.quot.space.dim_top]
  have : Onto .univ (R.C ^ l.length * η) (R.type L l X') (R.type L l Y') := (key (W := ![X', Y', k.quot]) (Fin.cases v' (Fin.cases w' (Fin.cases (w'.quot k) nofun)))
    hom k.mkQ (LinearMap.exact_map_mkQ_range f) f.range.mkQ_surjective).weaken (mul_le_mul_of_nonneg_left len (by positivity))
  have one : (System.image 1).subst (keep S) = .image 1 := congrArg₂ System.mk (funext fun _ => map_one _) (Subsingleton.elim ..)
  replace := this p
  rw [show p.subst (keep .univ) = p by simp only [System.subst, keep_eq (mem_polys _)], R.type_congr v' (v.mask S) pos (by rw [x.type, one_smul, z.type]),
    R.type_congr w' (w.mask S) one_pos y.type] at this
  simpa only [Pi.smul_apply, one_smul, R.type_mask v sub, R.type_mask w sub, one] using this

theorem cotype_le (h : Splits S T l L X) (p : System G) : ∃ k : (X.mask T).Stable ((X.mask S).solved p),
    R.type L l X (.image 1) - R.type L l X (p.subst (keep S)) ≤ R.type L l k.quot (.image 1) := by
  let P : Ops G V := ⟨power X.space p.ι, fun g => ((X.mask T).op g).compLeft _⟩
  have row (a) : P.IsHom (X.mask T) .univ ((X.mask S).row a) := fun g i v => by
    simp only [Ops.row, LinearMap.sum_apply, map_sum, X.act_mask]
    exact Finset.sum_congr rfl fun j _ => h.isHom (keep_mem _) g i (v j)
  have sol : P.Stable (⨅ k, ((X.mask S).row (p.b k)).ker) := fun g v m => Submodule.mem_iInf _ |>.2 fun k => Ops.Stable.bot.comap (row _) g v (Submodule.mem_iInf _ |>.1 m k)
  have k : (X.mask T).Stable ((X.mask S).solved p) := sol.map (row _)
  let W (i : Option Bool) : Ops G V := i.elim (X.mask T) (cond · sol.sub k.quot)
  have w := h.valid.mask T
  have v : ∀ i, L.Valid (W i)
    | none => w
    | some false => w.quot k
    | some true => .sub (X := P) (fun m g n a => LinearMap.ext fun x => funext fun i => congr($((w m g n a).eq) (x i))) sol
  obtain ⟨s, runs⟩ := R.exists_runs l W v
  have same : (L.arrows l).EqOn X.op (W none).op := fun g m => (Set.indicator_of_mem (h.arrows m) _).symm
  let Y := s.word none X.op .of
  let π (i : p.ι) : (W (some true)).M →ₗ[V.R] (W none).M := .proj (φ := fun _ => X.M) i ∘ₗ Submodule.subtype _
  let F (a : p.ι → FreeRing G) : (W (some true)).M →ₗ[V.R] (W none).M := (X.mask S).row a ∘ₗ Submodule.subtype _
  have sum (a : p.ι → FreeRing G) : s.map _ _ (F a) = ∑ i, (Y.mask S).act (a i) ∘ₗ s.map _ _ (π i) := by
    have e {N : Submodule V.R (p.ι → X.M)} : (X.mask S).row a ∘ₗ N.subtype = ∑ i, X.act (keep S (a i)) ∘ₗ .proj (φ := fun _ => X.M) i ∘ₗ N.subtype :=
      LinearMap.ext (by simp [Ops.row, X.act_mask])
    rw [show F a = ∑ i, X.act (keep S (a i)) ∘ₗ π i from e]
    refine (Finset.sum_hom_rel (r := fun f g => (W (some true)).IsHom (W none) (L.arrows l) f ∧ s.map _ _ f = g) ⟨.zero, s.map_zero ..⟩ fun i f g e => ?_).2
    obtain ⟨x, y⟩ := runs.act_eq (i := none) h.valid same h.tag (keep_mem (a i))
    have z : (W (some true)).IsHom (W none) (L.arrows l) (π i) := fun _ _ _ => rfl
    exact ⟨(x.comp z).add e.1, (s.map_add (x.comp z) e.1).trans (by rw [s.map_comp z x, e.2, Y.act_mask, ← y])⟩
  have a : (W (some true)).IsHom (W none) (L.arrows l) (F p.a) := (row _).mono.comp sol.subtype
  have b : (W none).IsHom (W (some false)) (L.arrows l) (Submodule.mkQ _) := k.mkQ
  have e := Mod.dim_map (s.map none (some false) (Submodule.mkQ _)) ⊤
  rw [Submodule.map_top, LinearMap.range_eq_top.2 (s.onto b (Submodule.mkQ_surjective _)), top_inf_eq, Mod.dim_top, Mod.dim_top,
    (s.exact a b (fun x => (Submodule.Quotient.mk_eq_zero _).trans ⟨fun ⟨v, m, e⟩ => ⟨⟨v, m⟩, e⟩, fun ⟨v, e⟩ => ⟨v.1, v.2, e⟩⟩) (Submodule.mkQ_surjective _)).linearMap_ker_eq] at e
  refine ⟨k, ?_⟩
  rw [show R.type L l k.quot = _ from runs.type_eq (v (some false)), show R.type L l X = Y.type from (runs.word none h.valid same).2.symm, ← Y.type_mask]
  simp only [Ops.type_one, e]
  refine sub_le_sub_left (Y.space.dim_mono ?_) _
  rintro _ ⟨x, rfl⟩
  refine Ops.mem_solved.2 ⟨fun i => s.map _ _ (π i) x, fun j => ?_, by rw [sum, LinearMap.sum_apply]; rfl⟩
  have := congr($(sum (p.b j)) x)
  rw [show F (p.b j) = 0 from LinearMap.ext fun v => Submodule.mem_iInf _ |>.1 v.2 j, s.map_zero, LinearMap.sum_apply] at this
  exact this.symm

theorem onto_multiple (v : L.Valid X) (tag : ∀ g ∈ S, ∀ m ∈ l, L.tag m g = 1) (le : R.C ^ l.length ≤ r) : Onto S 0 (r • X.type) (R.type L l X) := fun p => by
  obtain ⟨k, h⟩ := R.cotype_le (T := L.arrows l) ⟨v, le_rfl, tag, fun g i => Ops.isHom_iff.1 (v.isHom fun m k e => by
    simpa using congr(FreeRing.lift (R := ℤ) 0 $(e.symm.trans (tag g i m k))))⟩ p
  refine h.trans ((R.type_le l).trans ((mul_le_mul_of_nonneg_right le k.quot.space.len_nonneg).trans_eq ?_))
  have := Mod.dim_map (A := X.space) (B := k.quot.space) (Submodule.mkQ _) ⊤
  simp only [Submodule.map_top, Submodule.range_mkQ, Mod.dim_top, top_inf_eq, Submodule.ker_mkQ] at this
  rw [k.quot.space.dim_top.symm.trans this, Pi.smul_apply, Pi.smul_apply, ← X.type_mask, X.type_one, add_zero, ← smul_sub]; rfl

variable (L) in
def Regular (C η a : ℝ) (m : ℕ) (t₀ t : System G → ℝ) : Prop := ∀ ⦃V⦄ ⦃X : Ops G V⦄ ⦃δ N : ℝ⦄, L.Valid X → 0 < N → Onto (L.arrows [m]) 0 (N • t₀) X.type →
  Onto (L.arrows [m]) δ t X.type → t (.image 1) ≤ X.space.len + δ → a ≤ R.type L [m] X (.image 1) + C * (δ + N * η)

theorem Regular.smul {R : Rule A B} {C a m} (h : R.Regular L C η a m t' t) (p : 0 < r) : R.Regular L C η (r * a) m t' (r • t) := fun V X δ N v pos all onto le => by
  have q := inv_pos.2 p
  obtain ⟨_, Y, y⟩ := X.exists_scale q.le
  have := @h _ Y (r⁻¹ * δ) _ (v.like y) (mul_pos q pos) (by simpa [y.type, mul_smul] using all.smul q.le) (by simpa [y.type, p.ne'] using onto.smul q.le)
    (by rwa [y.len, ← mul_add, le_inv_mul_iff₀ p])
  rw [R.type_congr (v.like y) v q y.type, Pi.smul_apply, smul_eq_mul] at this
  exact (le_inv_mul_iff₀ p).1 (this.trans_eq (by ring))

variable (L) in
structure Peels (c C η : ℝ) (n : ℕ) (S : ℕ → Set G) (Y : ℕ → Ops G V) : Prop where
  nonneg : 0 ≤ η
  valid (m) : L.Valid (Y m)
  anti : Antitone S
  arrows : ∀ m < n, L.arrows [m] ⊆ S m
  regular : ∀ m < n, ∀ j ≤ m, R.Regular L (2 * C) η (c * (Y (m + 1)).space.len - η) m (Y j).type (Y m).type
  onto : ∀ m < n, Onto (S (m + 1)) η (c • (Y (m + 1)).type) (R.type L [m] (Y m))

structure _root_.FormsAsCovers.Summit.Far.Words.Near (S : Set G) (η : ℝ) (t t' : System G → ℝ) : Prop where
  onto : Onto S η t t'
  len : t (.image 1) ≤ t' (.image 1) + η

theorem abs_le_of_near {k y} (v : L.Valid X) (w : L.Valid Y) (p : 0 ≤ r) (h : Near S η (r • R.type L k X) (R.type L l Y)) (z : 0 ≤ η) (m : y ∈ polys S) :
    |R.type L l Y (.image y) - r * R.type L k X (.image y)| ≤ 2 * η := by
  obtain ⟨⟨_, X', -, a⟩, _, Y', -, b⟩ := And.intro (R.exists_word v k) (R.exists_word w l)
  obtain ⟨_, Z, e⟩ := X'.exists_scale p
  rw [← smul_eq_mul r, ← Pi.smul_apply r]
  rw [← a, ← b, ← e.type] at h ⊢
  exact abs_le.2 ⟨by linarith [h.len, h.onto.corank_le m], by linarith [h.onto.rank_le m]⟩

theorem exists_peels {c : NNReal} (p : 0 < (c : ℝ)) (C : NNReal) (k : ℕ) : ∃ E : NNReal, ∀ ⦃G A B V⦄ ⦃R : Rule A B⦄ ⦃L : Layout G A B⦄ ⦃η n S⦄ ⦃Y : ℕ → Ops G V⦄ m, R.C ≤ C →
    m + k ≤ n → R.Peels L c C η n S Y → Near (S (m + k)) (E * η) ((c : ℝ) ^ k • (Y (m + k)).type) (R.type L (.range' m k) (Y m)) := by
  induction k with
  | zero => exact ⟨0, by intros; constructor <;> simp [type, Onto.refl]⟩
  | succ k h =>
  obtain ⟨E, h⟩ := h
  refine ⟨2 * C * (E + (C + 1) ^ k) + c ^ k, fun G A B V R L η n S Y m le lt P => ?_⟩
  obtain ⟨onto, len⟩ := h m le (by omega) P
  obtain ⟨_, X, v, e⟩ := R.exists_word (P.valid m) (.range' m k)
  have z := P.nonneg
  have q := pow_pos p k
  rw [← e] at onto len
  rw [X.type_one] at len
  rw [List.range'_1_concat, ← R.type_append (P.valid m) v e, ← add_assoc m]
  push_cast
  constructor
  · rw [pow_succ, mul_smul]
    refine (((P.onto _ lt).smul q.le).trans ((R.onto (P.valid _) v (P.arrows _ lt) q onto).mono (P.anti (m + k).le_succ))).weaken ?_
    grw [List.length_singleton, pow_one, le]
    linarith [show 0 ≤ C * (E + 2 * (C + 1) ^ k) * η by positivity]
  · have all := R.onto_multiple (S := L.arrows [m + k]) (l := .range' m k) (r := (C + 1) ^ k) (P.valid m)
      (by rintro _ ⟨j, i, a, rfl⟩ j' i'; exact (L.tag_arrow ..).trans (ite_eq_right (by grind))) (by rw [List.length_range']; gcongr; linarith [NNReal.coe_mono le])
    have := (P.regular (m + k) lt m (m.le_add_right k)).smul q v (by positivity) (e ▸ all) (onto.mono (P.arrows _ lt)) len
    simp only [pow_succ, Pi.smul_apply, Ops.type_one, smul_eq_mul]
    linarith

theorem exists_last {c : NNReal} (p : 0 < (c : ℝ)) (C : NNReal) (k : ℕ) : ∃ E : NNReal, ∀ ⦃G A B V⦄ ⦃R : Rule A B⦄ ⦃L : Layout G A B⦄ ⦃η n S T⦄ ⦃X : Ops G V⦄ ⦃Y : ℕ → Ops G V⦄,
    R.C ≤ C → k < n → R.Peels L c C η n S Y → L.Valid X → L.arrows [k] ⊆ T → T ⊆ S k → Onto T η X.type (Y k).type →
      R.type L [k] X (.image 1) ≤ c * (Y (k + 1)).space.len + η → Near T (E * η) ((c : ℝ) ^ k • R.type L [k] X) (R.type L (.range (k + 1)) (Y 0)) := by
  obtain ⟨⟨E, a⟩, E', b⟩ := And.intro (exists_peels p C k) (exists_peels p C (k + 1))
  refine ⟨C * (c ^ k + E) + (E' + c ^ k), fun G A B V R L η n S T X Y le lt P w arr sub onto len => ?_⟩
  replace a := (a 0 le (by omega) P).onto
  replace b := (b 0 le (by omega) P).len
  obtain ⟨_, Z, v, e⟩ := R.exists_word (P.valid 0) (.range k)
  rw [zero_add, ← List.range_eq_range'] at a b
  have z := P.nonneg
  have q := pow_pos p k
  push_cast
  constructor
  · rw [List.range_succ, ← R.type_append (P.valid 0) v e]
    refine (R.onto w v arr q (e ▸ (onto.smul q.le).trans (a.mono sub))).weaken ?_
    grw [List.length_singleton, pow_one, le]
    linarith [show 0 ≤ (E' + c ^ k) * η by positivity]
  · simp only [Pi.smul_apply, smul_eq_mul, Ops.type_one, pow_succ] at b ⊢
    linarith [mul_le_mul_of_nonneg_left len q.le, show 0 ≤ C * (c ^ k + E) * η by positivity]

end Rule

end FormsAsCovers.Summit.Far.Words

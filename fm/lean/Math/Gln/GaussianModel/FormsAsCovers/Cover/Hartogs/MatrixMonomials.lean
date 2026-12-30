import Gln.GaussianModel.FormsAsCovers.Cover.Defs

noncomputable section

namespace FormsAsCovers.Cover.Hartogs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub
open Grand (link rel_link link_mem)

variable {Ω Ω' : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {A B : Ω.Sub (ι ⊕ κ)} {K K' S S' : Ω.Sub Unit} {T T' : Set Site}

@[simp] theorem rel_relAdd {x y} : (relAdd A B).Rel x y ↔ ∃ a b, A.Rel x a ∧ B.Rel x b ∧ a + b = y := by
  rw [Lin.Sub.Rel, relAdd, mem_map]
  constructor
  · rintro ⟨u, ⟨a, b⟩, e⟩
    obtain rfl : (fun i => u (.inl i)) = x := funext fun i => by simpa using congrFun e (.inl i)
    exact ⟨fun i => u (.inr (.inl i)), fun i => u (.inr (.inr i)), by simpa using mem_iff_rel.1 (mem_comap.1 a), by simpa using mem_iff_rel.1 (mem_comap.1 b),
      funext fun i => by simpa using congrFun e (.inr i)⟩
  · rintro ⟨a, b, p, q, rfl⟩
    exact ⟨Sum.elim x (Sum.elim a b), mem_inf.2 ⟨mem_comap.2 (mem_iff_rel.2 (by simpa using p)), mem_comap.2 (mem_iff_rel.2 (by simpa using q))⟩, by ext (i | i) <;> simp⟩

@[simp] theorem rel_pow {x y} : (S.pow (Unit ⊕ Unit)).Rel x y ↔ x ∈ S ∧ y ∈ S := by simp [Lin.Sub.Rel, Unique.forall_iff]

def IsMatrix (A : Ω.Sub (ι ⊕ κ)) : Prop := A.map .fst = ⊤ ∧ A.comap .inr = ⊥

theorem isMatrix_iff : IsMatrix A ↔ (∀ x, ∃ y, A.Rel x y) ∧ ∀ y, A.Rel 0 y → y = 0 := by
  rw [IsMatrix, eq_top_iff, eq_bot_iff, ← relImage_bot]
  simp [SetLike.le_def, mem_map_fst, -mem_map]

namespace IsMatrix
variable (a : IsMatrix A)
include a

protected theorem hom (φ : Hom Ω Ω') : IsMatrix (φ A) := by simp only [IsMatrix, ← Hom.map_map, ← Hom.map_comap, a.1, a.2]; simp

protected theorem relComp {C : Ω.Sub (μ ⊕ ι)} (c : IsMatrix C) : IsMatrix (A.relComp C) := by 
  simp only [isMatrix_iff, rel_relComp] at *
  exact ⟨fun x => let ⟨y, r⟩ := c.1 x; (a.1 y).imp fun _ s => ⟨y, r, s⟩, by grind⟩

protected theorem relAdd (b : IsMatrix B) : IsMatrix (relAdd A B) := by
  simp only [isMatrix_iff, rel_relAdd] at *
  exact ⟨fun x => ⟨_, _, _, (a.1 x).choose_spec, (b.1 x).choose_spec, rfl⟩, fun _ ⟨_, _, p, q, e⟩ => by rw [← e, a.2 _ p, b.2 _ q, add_zero]⟩

theorem rk_eq [Ranked Ω] : rk A = Nat.card ι := by simpa [a.1, a.2] using (rk_map_fst_add (R := A)).symm

theorem eq_of_le [Ranked Ω] (b : IsMatrix B) (l : A ≤ B) : A = B := eq_of_le_of_rk_le l (by rw [a.rk_eq, b.rk_eq])

end IsMatrix

abbrev proj (K S : Ω.Sub ι) : Ω.Sub (ι ⊕ ι) := link K ⊤ S

@[simp] theorem map_proj (φ : Hom Ω Ω') (K S : Ω.Sub ι) : φ (proj K S) = proj (φ K) (φ S) := by simp [proj, link]

theorem isMatrix_proj {K S : Ω.Sub ι} (h : IsCompl K S) : IsMatrix (proj K S) := by
  refine isMatrix_iff.2 ⟨fun x => ?_, fun y r => mem_bot.1 (h.inf_eq_bot.le (mem_inf.2 ⟨by simpa using (rel_link.1 r).2, (rel_link.1 r).1.2⟩))⟩
  obtain ⟨a, p, b, q, rfl⟩ := mem_sup.1 (h.sup_eq_top.ge (show x ∈ _ by simp))
  exact ⟨b, by simp [p, q]⟩

theorem isCompl_iff_rk [Ranked Ω] {K S : Ω.Sub ι} : IsCompl K S ↔ rk (K ⊓ S) = 0 ∧ rk K + rk S = Nat.card ι := by
  refine ⟨fun h => by simp [← rk_sup_add_inf K S, h.inf_eq_bot, h.sup_eq_top], fun h => .of_eq (by simpa using h.1) (eq_of_le_of_rk_le le_top ?_)⟩
  rw [rk_top]; linarith [rk_sup_add_inf K S, h.1, h.2]

variable [Tensor Ω]

theorem proj_sup (h : IsCompl K S) (h' : IsCompl K' S') (o : On T K ∧ On T S) (o' : On T' K' ∧ On T' S') (d : Disjoint T T') :
    IsCompl (K ⊔ K') (S ⊓ S') ∧ (proj K S).relComp (proj K' S') = proj (K ⊔ K') (S ⊓ S') := by
  have m := (isMatrix_proj h).relComp (isMatrix_proj h')
  have le : (proj K S).relComp (proj K' S') ≤ proj (K ⊔ K') (S ⊓ S') := rel_le_iff.2 fun x z r => by
    obtain ⟨y, ⟨s', k'⟩, s, k⟩ : ∃ y, (y ∈ S' ∧ x - y ∈ K') ∧ z ∈ S ∧ y - z ∈ K := by simpa using r
    obtain ⟨a, p, b, q, rfl⟩ := mem_sup.1 (((On.indep o.1 o'.2 d).sup_inf (On.indep o.2 o'.2 d)).le (show y ∈ _ by simpa [h.sup_eq_top]))
    obtain rfl : b = z := sub_eq_zero.1 (mem_bot.1 (h.inf_eq_bot.le (mem_inf.2 ⟨by simpa [add_sub_assoc] using sub_mem k (mem_inf.1 p).1, sub_mem (mem_inf.1 q).1 s⟩)))
    exact rel_link.2 ⟨⟨by simp, q⟩, mem_sup.2 ⟨_, k, _, k', by abel⟩⟩
  have top : K ⊔ K' ⊔ S ⊓ S' = ⊤ := eq_top_iff.2 fun x _ =>
    let ⟨_, r⟩ := (isMatrix_iff.1 m).1 x; let r := rel_link.1 (rel_le_iff.1 le _ _ r); mem_sup.2 ⟨_, r.2, _, r.1.2, by abel⟩
  have r : rk (K ⊔ K') + rk (S ⊓ S') = Nat.card Unit := by
    rw [(On.indep o.1 o'.1 d).rk_sup, (On.indep o.2 o'.2 d).rk_inf, eq_sub_of_add_eq (isCompl_iff_rk.1 h).2, eq_sub_of_add_eq (isCompl_iff_rk.1 h').2]; simp
  have c := isCompl_iff_rk.2 ⟨by have := rk_sup_add_inf (K ⊔ K') (S ⊓ S'); rw [top, rk_top] at this; linarith, r⟩
  exact ⟨c, m.eq_of_le (isMatrix_proj c) le⟩

inductive Poly (k : Class Ω) (x : Ω.Sub (Unit ⊕ Unit)) : ℕ → Ω.Sub (Unit ⊕ Unit) → Prop
  | const {a} : k a → IsMatrix a → Poly k x 0 a
  | copy (g) : Poly k x 1 (perm g x)
  | mul {m n a b} : Poly k x m a → Poly k x n b → Poly k x (m + n) (a.relComp b)
  | add {m n a b} : Poly k x m a → Poly k x n b → Poly k x (m + n) (relAdd a b)

variable {k P : Class Ω} {x a : Ω.Sub (Unit ⊕ Unit)} {n : ℕ} {Φ : Ω.Sub ((Unit ⊕ Unit) ⊕ Unit)}

theorem Poly.isMatrix (h : Poly k x n a) (m : IsMatrix x) : IsMatrix a := by
  induction h with
  | const _ h => exact h
  | copy g => exact m.hom (perm g).toHom
  | mul _ _ a b => exact a.relComp b
  | add _ _ a b => exact a.relAdd b

theorem Poly.mem (h : Poly k x n a) (l : k ≤ P) (m : ∀ g, P (perm g x)) : P a := by
  induction h with
  | const h => exact l h
  | copy g => exact m g
  | mul _ _ a b => exact Class.relComp _ a b
  | add _ _ a b => unfold relAdd; in_class

abbrev vertical : Ω.Sub (Unit ⊕ Unit) := .prod ⊥ ⊤

theorem poly_pack (ext : ∀ X : Ω.Sub Unit, k X → ∃ Y, k Y ∧ IsCompl X Y) {g} (m : IsMatrix (perm g x)) (p : IsPacking Φ) (c : k Φ) (i : Indep (perm g x) Φ) :
    IsCompl (pack Φ (perm g x)) (pack Φ vertical) ∧ Poly k x 1 (proj (pack Φ (perm g x)) (pack Φ vertical)) := by
  have compl : IsCompl (pack Φ (perm g x)) (pack Φ vertical) := by
    have : perm g x ⊓ vertical = ⊥ := eq_bot_iff.2 <| rel_le_iff.2 fun u v r => by
      obtain ⟨r, rfl⟩ : (perm g x).Rel u v ∧ u = 0 := by simpa using r
      simp [(isMatrix_iff.1 m).2 v r]
    rw [isCompl_iff_rk, ← p.packs.pack_inf, this, p.packs.pack_bot, p.rk_pack i, p.rk_pack (by indep), m.rk_eq]; norm_num
  have inv : IsMatrix Φ.relSymm := isMatrix_iff.2 ⟨fun w => by simpa using mem_map_snd.1 (p.target.ge (show w ∈ _ by simp)),
    fun u r => (p.packs.eq_iff (rel_relSymm.1 r) (Rel.zero (R := Φ))).2 rfl⟩
  have coord (f : Mat _ Unit) : Poly k x 0 ((relOfMat f).relComp Φ.relSymm) := .const (Class.relComp _ (by simp) (Class.relSymm _ c)) (.relComp (by simp [isMatrix_iff]) inv)
  have : k (Φ.relComp (relOfMat .inr)) := Class.relComp _ c (by simp)
  obtain ⟨Y, y, h⟩ := ext _ (Class.map (f := .fst) _ this)
  have q := isMatrix_iff.1 (isMatrix_proj h.symm)
  have b : Poly k x 0 ((Φ.relComp (relOfMat .inr)).relComp (proj Y ((Φ.relComp (relOfMat .inr)).map .fst))) := by
    refine .const (Class.relComp _ (by in_class) (link_mem y (Class.top _) (by in_class))) (isMatrix_iff.2 ⟨fun u => ?_, fun w r => ?_⟩)
    · obtain ⟨v, r⟩ := q.1 u
      exact (mem_map_fst.1 (rel_link.1 r).1.2).imp fun w s => rel_relComp.2 ⟨v, r, s⟩
    · obtain ⟨v, r, s⟩ := rel_relComp.1 r
      exact (p.packs.eq_iff (show Φ.Rel 0 w by simpa [q.2 v r] using s) (Rel.zero (R := Φ))).1 rfl
  have e := b.mul ((coord .snd).add ((Poly.copy g).mul (coord (-.fst))))
  refine ⟨compl, ((isMatrix_proj compl).eq_of_le (e.isMatrix (by simpa using m.hom (perm g⁻¹).toHom)) (rel_le_iff.2 fun w s r => ?_)).symm ▸ e⟩
  obtain ⟨⟨-, hs⟩, hk⟩ := rel_link.1 r
  obtain ⟨⟨t, v, a : Φ.Rel _ _⟩, u, r, b : Φ.Rel _ _⟩ := And.intro (mem_pack.1 hs) (mem_pack.1 hk)
  replace v : ∀ i, t (.inl i) = 0 := congrFun (mem_bot.1 (mem_prod.1 v).1)
  have sum : Φ.relSymm.Rel w (t + u) := by simpa using a.add b
  have last : (Φ.relComp (relOfMat .inr)).Rel (fun i => t (.inr i)) s := rel_relComp.2 ⟨t, rel_relOfMat.2 (by ext (i | i) <;> simp [v]), a⟩
  exact rel_relComp.2 ⟨_, rel_relAdd.2 ⟨_, _, rel_relComp.2 ⟨_, sum, rel_relOfMat.2 rfl⟩,
    rel_relComp.2 ⟨_, rel_relComp.2 ⟨_, sum, rel_relOfMat.2 (by ext; simp [v])⟩, (mem_iff_rel.1 r).neg⟩, by ext; simp⟩,
    rel_relComp.2 ⟨_, rel_link.2 ⟨⟨by simp, mem_map_fst.2 ⟨_, last⟩⟩, (sub_self fun i => t (.inr i)).symm ▸ zero_mem _⟩, last⟩⟩

theorem exists_fresh (X : Ω.Sub ι) (c : T.Countable) : ∃ (g : _) (U : Set Site), U.Countable ∧ Disjoint T U ∧ On U (perm g X) :=
  let ⟨_, u, o⟩ := GaussianFoundations.exists_on X; let ⟨g, _, d⟩ := GaussianFoundations.exists_copy Set.countable_empty u c (by simp); ⟨g, _, u.image g, d, On.image o g⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {K K' S S' : L.Sub Unit} {x : L.Sub (Unit ⊕ Unit)} {m : ℕ}

variable (c x n T K S) in
structure IsRow : Prop where
  countable : T.Countable
  on : On T K ∧ On T S
  alg : c.Alg K
  bdl : Bdl K
  const : c.C S
  compl : IsCompl K S
  rk_eq : rk S = (1 / 2) ^ n
  ht_eq : ht K = n * rk S * ht x
  h1_le (δ) : h1 ⊥ K δ ≤ n * h1 ⊥ x δ
  poly : Poly c.C.toClass x n (proj K S)

theorem IsRow.one_sub_rk_eq_rk (h : IsRow T n c K S x) : 1 - rk K = rk S := by simpa using (eq_sub_of_add_eq' (isCompl_iff_rk.1 h.compl).2).symm

theorem IsRow.mul (h : IsRow T n c K S x) (k : IsRow T' m c K' S' x) (d : Disjoint T T') : IsRow (T ∪ T') (n + m) c (K ⊔ K') (S ⊓ S') x := by
  obtain ⟨compl, e⟩ := proj_sup h.compl k.compl h.on k.on d
  have r := (On.indep h.on.2 k.on.2 d).rk_inf
  refine ⟨h.1.union k.1, ⟨Class.sup _ (On.mono h.on.1 (by simp)) (On.mono k.on.1 (by simp)), Class.inf _ (On.mono h.on.2 (by simp)) (On.mono k.on.2 (by simp))⟩,
    Class.sup _ h.alg k.alg, Bdl.sup h.bdl k.bdl, Class.inf _ h.const k.const, compl, by rw [r, h.rk_eq, k.rk_eq, pow_add], ?_, fun δ => ?_, e ▸ h.poly.mul k.poly⟩
  · rw [(On.indep h.on.1 k.on.1 d).ht_sup h.bdl k.bdl, h.one_sub_rk_eq_rk, k.one_sub_rk_eq_rk, h.ht_eq, k.ht_eq, r]; push_cast; ring
  · have := h1_sup_sup (isSubbundlePair_bot h.bdl) (isSubbundlePair_bot k.bdl) δ
    rw [sup_idem] at this; push_cast; linarith [h.h1_le δ, k.h1_le δ]

variable (rich : (Powers.Bands.consts c).Rich)
include rich

theorem exists_packing (u : T.Countable) : ∃ (Φ : L.Sub ((Unit ⊕ Unit) ⊕ Unit)) (U : Set Site), U.Countable ∧ Disjoint T U ∧ On U Φ ∧ IsPacking Φ ∧ c.C Φ :=
  let ⟨Φ, p, k⟩ := rich.packings (Unit ⊕ Unit); let ⟨g, U, u, d, o⟩ := exists_fresh Φ u; ⟨_, U, u, d, o, p.perm g, c.const_perm.2 k⟩

theorem exists_const_compl {X : L.Sub ι} (h : c.C X) : ∃ Y, c.C Y ∧ IsCompl X Y := rich.exists_isCompl (rich.swaps_iff_le_exchangeable.1 rich.swaps h)

theorem exists_row (a : c.Alg x) (b : Bdl x) (m : IsMatrix x) (n) (u : T'.Countable) : ∃ T K S, Disjoint T' T ∧ IsRow T n c K S x := by
  induction n with
  | zero => exact ⟨∅, ⊥, ⊤, by simp, by simp, by simp, Class.bot _, Class.bot _, Class.top _, isCompl_bot_top, by simp, by simp, by simp,
      .const (link_mem (Class.bot _) (Class.top _) (Class.top _)) (isMatrix_proj isCompl_bot_top)⟩
  | succ n h =>
    obtain ⟨T, K, S, d, h⟩ := h
    obtain ⟨g, U, cU, dU, o⟩ := exists_fresh x (u.union h.1)
    obtain ⟨Φ, V, cV, dV, o', p, k⟩ := exists_packing rich ((u.union h.1).union cU)
    simp only [Set.disjoint_union_left] at dU dV
    have i := On.indep o o' dV.2; have b' := (subbundle_perm_iff g).2 b; have N := c.C.neutral k
    have r : rk (pack Φ vertical) = 1 / 2 := by rw [p.rk_pack (by indep)]; simp
    obtain ⟨compl, poly⟩ := poly_pack (k := c.C.toClass) (fun _ => exists_const_compl rich) (m.hom (perm g).toHom) p k i
    replace o : On (U ∪ V) _ := On.mono o (by simp)
    replace o' : On (U ∪ V) _ := On.mono o' (by simp)
    refine ⟨_, _, _, by simp [d, dU, dV], h.mul (T' := U ∪ V) ⟨cU.union cV, ⟨Class.pack _ o' o, Class.pack _ o' (by in_class)⟩,
      Class.pack _ (c.alg_of_const k) (c.alg_perm.2 a), Class.pack _ N.1 b', Class.pack _ k (by in_class), compl, by simp [r], ?_, fun δ => ?_, poly⟩ (by simp [dU, dV])⟩
    · rw [p.ht_pack N b' i, ht_perm g b, r]; simp [div_eq_inv_mul]
    · have e := ((alike_perm g (isSubbundlePair_bot b)).trans (p.alike N ((isSubbundlePair_bot b).perm g) (by simp) i)).h1_eq δ
      simp [p.packs.pack_bot] at e
      push_cast; linarith [h1_nonneg (isSubbundlePair_bot b) δ]

end FormsAsCovers.Cover.Hartogs

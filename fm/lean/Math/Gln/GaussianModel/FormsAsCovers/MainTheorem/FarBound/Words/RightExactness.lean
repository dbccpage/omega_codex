import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Types
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.OrderedWords.Basic

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Function

variable {G G' A B ι : Type} {V V' : Values} {S : Set G} {m : ℕ} {l : List ℕ} {r : ℝ}

theorem Ops.isHom_iff {X : Ops G V} {f} : X.IsHom X S f ↔ ∀ g ∈ S, Commute f (X.op g) := forall₂_congr fun g _ => (LinearMap.ext_iff (f := f * X.op g) (g := X.op g * f)).symm

namespace Stage

variable {X : ι → Ops G V} (s : Stage S B X) {i j : ι} {f g : Module.End V.R (X i).M}

@[simp] theorem map_zero (i j) : s.map i j 0 = 0 := by simpa using s.map_add (i := i) (j := j) .zero .zero

theorem map_mul (h : (X i).IsHom (X i) S f) (k : (X i).IsHom (X i) S g) : s.map i i (f * g) = s.map i i f * s.map i i g := s.map_comp k h

theorem commute (h : (X i).IsHom (X i) S f) (y) : Commute (s.map i i f) ((s.obj i).act y) := LinearMap.ext ((s.hom h).act y)

theorem word_hom {u} (h : (X i).IsHom (X j) S u) {ω ω'} {tag : G' → FreeRing B} {g}
    (k : tag g ≠ 0 → (X i).IsHom (X i) S (ω g) ∧ (X j).IsHom (X j) S (ω' g)) (e : ∀ v, u (ω g v) = ω' g (u v)) (v) :
    s.map i j u ((s.word i ω tag).op g v) = (s.word j ω' tag).op g (s.map i j u v) := by
  by_cases z : tag g = 0
  · simp [z]
  have := (s.map_comp (k z).1 h).symm.trans ((congrArg _ (LinearMap.ext e)).trans (s.map_comp h (k z).2))
  exact (LinearMap.congr_fun this _).trans (congrArg (s.map j j (ω' g)) ((s.hom h).act _ v))

theorem act_eq {ω} {tag : G' → FreeRing B} {T a} (h : ∀ g ∈ T, (X i).IsHom (X i) S (ω g) ∧ (s.obj i).act (tag g) = 1) (m : a ∈ Orders.polys T) :
    (X i).IsHom (X i) S (Ops.act ⟨_, ω⟩ a) ∧ (s.word i ω tag).act a = s.map i i (Ops.act ⟨_, ω⟩ a) := by
  have hom {a} (m : a ∈ Orders.polys T) : (X i).IsHom (X i) S (Ops.act ⟨_, ω⟩ a) := Ops.isHom_iff.2 fun g k =>
    (Orders.commute_polys (Ops.act ⟨_, ω⟩) m fun b i => by simpa using (Ops.isHom_iff.1 (h b i).1 g k).symm).symm
  refine ⟨hom m, ?_⟩
  induction m using Subring.closure_induction with
  | mem _ m => obtain ⟨g, m, rfl⟩ := m; simp [(h g m).2]
  | zero => simp
  | one => simpa using (s.map_id i).symm
  | add _ _ m k a b => simpa [a, b] using (s.map_add (hom m) (hom k)).symm
  | mul _ _ m k a b => simpa [a, b] using (s.map_mul (hom m) (hom k)).symm
  | neg _ m a => simpa [a, neg_eq_iff_add_eq_zero] using s.map_add (hom m) (hom (neg_mem m)) |>.symm

end Stage

namespace Layout

variable (L : Layout G A B)

def arrows (l : List ℕ) : Set G := {g | ∃ m ∈ l, ∃ a, L.arr m a = g}

variable {L}

theorem Valid.isHom {X : Ops G V} (v : L.Valid X) {g} (n : ∀ m ∈ l, L.tag m g ≠ 0) : X.IsHom X (L.arrows l) (X.op g) :=
  Ops.isHom_iff.2 fun _ ⟨m, i, a, e⟩ => e ▸ v m g (n m i) a

theorem Valid.isHom_comap {X : Ops A V} {ω} (v : L.Valid ⟨X.space, ω⟩) (e : ω ∘ L.arr m = X.op) {g} (n : L.tag m g ≠ 0) : X.IsHom X .univ (ω g) :=
  Ops.isHom_iff.2 fun a _ => congrFun e a ▸ v m g n a

theorem Valid.word {X : ι → Ops A V} (s : Stage .univ B X) {i ω} (v : L.Valid ⟨(X i).space, ω⟩) (e : ω ∘ L.arr m = (X i).op) :
    L.Valid (s.word i ω (L.tag m)) := fun j g n a => by
  by_cases z : L.tag m g = 0
  · simp [z]
  by_cases same : j = m
  · simp [L.tag_arrow, same]
  have p := v.isHom_comap e z
  have q := v.isHom_comap e (g := L.arr j a) (by simp [L.tag_arrow, same])
  simp only [L.tag_arrow, same, ↓reduceIte, map_one, mul_one]
  exact .mul_left ((s.map_mul p q).symm.trans ((congrArg _ (v j g n a)).trans (s.map_mul q p))) (s.commute q _).symm

end Layout

namespace Rule

variable (R : Rule A B) {L : Layout G A B} {X Y Z : Ops G V} {X' : Ops G V'}

theorem isLift_stage : R.IsLift (R.stage L m X) := (R.nonempty _).choose_spec

theorem type_congr (v : L.Valid X) (w : L.Valid X') (p : 0 < r) (e : X.type = r • X'.type) (l) : R.type L l X = r • R.type L l X' := by
  induction l generalizing V V' with
  | nil => exact e
  | cons m l h =>
    exact h (v.word (R.stage L m X) rfl) (w.word (R.stage L m X') rfl) (R.unique R.isLift_stage R.isLift_stage (L.arr m) _ X.op X'.op rfl rfl (v m) (w m) p e)

theorem type_cons {X : ι → Ops A V} {s : Stage .univ B X} (h : R.IsLift s) {i ω} (v : L.Valid ⟨(X i).space, ω⟩) (e : ω ∘ L.arr m = (X i).op) (l) :
    R.type L l (s.word i ω (L.tag m)) = R.type L (m :: l) ⟨_, ω⟩ := by
  have := R.unique h (R.isLift_stage (L := L) (m := m) (X := ⟨_, ω⟩)) (L.arr m) (L.tag m) (i := i) (i' := ()) ω ω e rfl (v m) (v m) one_pos (one_smul ..).symm
  rw [R.type_congr (v.word s e) (v.word (R.stage L m ⟨_, ω⟩) (i := ()) rfl) one_pos this, one_smul, type]

theorem type_append (v : L.Valid X) (w : L.Valid X') (e : X'.type = R.type L l X) (k) : R.type L k X' = R.type L (l ++ k) X := by
  induction l generalizing V with
  | nil => simpa using R.type_congr w v one_pos (by simpa [type] using e) k
  | cons m l h => exact h (v.word (R.stage L m X) rfl) e

theorem type_le (l) : R.type L l X (.image 1) ≤ R.C ^ l.length * X.space.len := by
  induction l generalizing V with
  | nil => simp [type]
  | cons m l h => grw [type, h, R.len_le R.isLift_stage, List.length_cons, pow_succ, mul_assoc]

variable (L l) in
structure Runs {X : ι → Ops G V} (s : Stage (L.arrows l) G X) : Prop where
  zero (i) {g} : ∀ m ∈ l, L.tag m g = 0 → (s.obj i).op g = 0
  one (i) {g} : (∀ m ∈ l, L.tag m g = 1) → (s.obj i).op g = 1
  word (i) {ω} : L.Valid ⟨(X i).space, ω⟩ → (L.arrows l).EqOn ω (X i).op → L.Valid (s.word i ω .of) ∧ (s.word i ω .of).type = R.type L l ⟨_, ω⟩

theorem exists_runs (l) (X : ι → Ops G V) (v : ∀ i, L.Valid (X i)) : ∃ s : Stage (L.arrows l) G X, R.Runs l L s := by
  induction l generalizing V with
  | nil =>
    exact ⟨⟨V, fun i => ⟨(X i).space, 1⟩, fun _ _ f => f, fun _ _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ e _ => e, fun _ => id⟩,
      by simp, fun _ _ _ => rfl, fun i ω w _ => by simpa [Stage.word, type] using w⟩
  | cons m l h =>
  obtain ⟨s, lift⟩ := R.nonempty fun i => (X i).comap (L.arr m)
  let Y (i) := s.word i (X i).op (L.tag m)
  obtain ⟨t, runs⟩ := h Y fun i => (v i).word s rfl
  have first {i j f} (k : (X i).IsHom (X j) (L.arrows (m :: l)) f) : ((X i).comap (L.arr m)).IsHom ((X j).comap (L.arr m)) .univ f :=
    fun a _ => k _ ⟨m, by simp, a, rfl⟩
  have rest {i j f} (k : (X i).IsHom (X j) (L.arrows (m :: l)) f) : (Y i).IsHom (Y j) (L.arrows l) (s.map i j f) := fun g ⟨n, mem, e⟩ =>
    s.word_hom (first k) (fun z => ⟨(v i).isHom_comap (X := (X i).comap (L.arr m)) rfl z, (v j).isHom_comap (X := (X j).comap (L.arr m)) rfl z⟩) (k g ⟨n, by simp [mem], e⟩)
  have new (i y) : (Y i).IsHom (Y i) (L.arrows l) ((s.obj i).act y) := Ops.isHom_iff.2 <| by
    rintro _ ⟨j, -, a, rfl⟩
    by_cases same : j = m
    · simp [Y, L.tag_arrow, same]
    · simpa [Y, L.tag_arrow, same] using (s.commute ((v i).isHom_comap (X := (X i).comap (L.arr m)) (g := L.arr j a) rfl (by simp [L.tag_arrow, same])) y).symm
  let u : Stage (L.arrows (m :: l)) G X :=
    { values := t.values
      obj i := t.word i (fun g => (s.obj i).act (L.tag m g)) .of
      map i j f := t.map i j (s.map i j f)
      hom k g _ := t.word_hom (rest k) (fun _ => ⟨new _ _, new _ _⟩) ((s.hom (first k)).act _)
      map_id i := (congrArg _ (s.map_id i)).trans (t.map_id i)
      map_comp a b := (congrArg _ (s.map_comp (first a) (first b))).trans (t.map_comp (rest a) (rest b))
      map_add a b := (congrArg _ (s.map_add (first a) (first b))).trans (t.map_add (rest a) (rest b))
      exact a b e o := t.exact (rest a) (rest b) (s.exact (first a) (first b) e o) (s.onto (first b) o)
      onto a o := t.onto (rest a) (s.onto (first a) o) }
  refine ⟨u, fun i g => List.forall_mem_cons.2 ⟨fun z => by simp [u, z], fun j mem z => by simp [u, runs.zero i j mem z]⟩, fun i g k => ?_, fun i ω w e => ?_⟩
  · obtain ⟨a, b⟩ := List.forall_mem_cons.1 k
    simpa [u, a, runs.one i b] using t.map_id i
  have here : ω ∘ L.arr m = ((X i).comap (L.arr m)).op := funext fun a => e ⟨m, by simp, a, rfl⟩
  have eq : u.word i ω .of = t.word i (s.word i ω (L.tag m)).op .of := congrArg (Ops.mk _) <| funext fun g => by
    simp only [u, Ops.act_of]
    by_cases! z : ∃ j ∈ m :: l, L.tag j g = 0
    · obtain z | ⟨j, mem, z⟩ := (List.exists_mem_cons_iff ..).1 z
      exacts [by simp [z], by simp [runs.zero i j mem z]]
    · have k : (X i).IsHom (X i) (L.arrows (m :: l)) (ω g) := fun a mem => by rw [← e mem]; exact w.isHom z a mem
      rw [← mul_assoc, ← t.map_mul (rest k) (new i _)]
  have next := w.word s here
  obtain ⟨a, b⟩ := runs.word i next fun g ⟨n, mem, k⟩ => by simp [Y, e ⟨n, by simp [mem], k⟩]
  rw [eq, b]
  exact ⟨a, R.type_cons lift w here l⟩

namespace Runs

variable {R} {X : ι → Ops G V} {s : Stage (L.arrows l) G X} (h : R.Runs l L s) {i j : ι}
include h

theorem type_eq (v : L.Valid (X i)) : R.type L l (X i) = (s.word i (X i).op .of).type := (h.word i v fun _ _ => rfl).2.symm

theorem gauge_eq (v : L.Valid (X i)) (y) : R.gauge L l y (X i) = (s.obj i).space.len - (s.obj i).space.dim ((s.word i (X i).op .of).act y).range := by
  rw [gauge, h.type_eq v, Ops.type_one, Ops.type_image]

theorem isHom (v : L.Valid (X i)) (w : L.Valid (X j)) {f} (k : (X i).IsHom (X j) .univ f) :
    (s.word i (X i).op .of).IsHom (s.word j (X j).op .of) .univ (s.map i j f) := fun g _ x => by
  by_cases! z : ∃ m ∈ l, L.tag m g = 0
  · obtain ⟨m, mem, z⟩ := z; simp [h.zero _ m mem z]
  · exact s.word_hom k.mono (fun _ => ⟨v.isHom z, w.isHom z⟩) (k g trivial) x

theorem act_eq {ω a} (v : L.Valid ⟨(X i).space, ω⟩) (e : (L.arrows l).EqOn ω (X i).op) (tag : ∀ g ∈ S, ∀ m ∈ l, L.tag m g = 1) (m : a ∈ Orders.polys S) :
    (X i).IsHom (X i) (L.arrows l) (Ops.act ⟨_, ω⟩ a) ∧ (s.word i ω .of).act a = s.map i i (Ops.act ⟨_, ω⟩ a) := by
  refine s.act_eq (fun g k => ⟨fun a mem => ?_, by simpa using h.one i (tag g k)⟩) m
  rw [← e mem]; exact v.isHom (fun n i => by simp [tag g k n i]) a mem

end Runs

variable (L l) in
structure Obeys (X : Ops G V) (Y : Ops G V') : Prop where
  valid : L.Valid Y
  zero ⦃a : FreeRing G⦄ : a ∈ Orders.polys {g | ∀ m ∈ l, L.tag m g = 1} → X.act a = 0 → Y.act a = 0
  comm ⦃g h : G⦄ : (∀ m ∈ l, Commute (L.tag m g) (L.tag m h)) → Commute (X.op g) (X.op h) → Commute (Y.op g) (Y.op h)

theorem exists_obeys (v : L.Valid X) (l) : ∃ (V' : Values) (Y : Ops G V'), Obeys l L X Y ∧ Y.type = R.type L l X := by
  induction l generalizing V with
  | nil => exact ⟨_, X, ⟨v, fun _ _ => id, fun _ _ _ => id⟩, rfl⟩
  | cons m l h =>
  let s := R.stage L m X
  obtain ⟨_, Y, k, e⟩ := h (v.word s (i := ()) rfl)
  have hom {g} (n : L.tag m g ≠ 0) := v.isHom_comap (X := X.comap (L.arr m)) rfl n
  refine ⟨_, Y, ⟨k.valid, fun a mem z => k.zero (Orders.polys_mono (by exact fun _ h j i => h j (.tail _ i)) mem) ?_, fun g h t c => k.comm (fun j i => t j (.tail _ i)) ?_⟩, e⟩
  · exact (s.act_eq (i := ()) (ω := X.op) (fun g t => ⟨hom (by simp [t m]), by simp [t m]⟩) mem).2.trans ((congrArg _ z).trans (s.map_zero ..))
  by_cases a : L.tag m g = 0
  · simp [a]
  by_cases b : L.tag m h = 0
  · simp [b]
  exact .mul_left (.mul_right ((s.map_mul (hom a) (hom b)).symm.trans ((congrArg _ c).trans (s.map_mul (hom b) (hom a)))) (s.commute (hom a) _))
    (.mul_right (s.commute (hom b) _).symm ((t m (.head _)).map _))

theorem exists_word (v : L.Valid X) (l) : ∃ (V' : Values) (Y : Ops G V'), L.Valid Y ∧ Y.type = R.type L l X :=
  let ⟨_, Y, h, e⟩ := R.exists_obeys v l; ⟨_, Y, h.valid, e⟩

theorem gauge_congr (v : L.Valid X) (w : L.Valid X') (p : 0 < r) (e : X.type = r • X'.type) (l y) : R.gauge L l y X = r * R.gauge L l y X' := by
  simp [gauge, R.type_congr v w p e, mul_sub]

theorem gauge_mem (v : L.Valid X) (l y) : R.gauge L l y X ∈ Set.Icc 0 (R.C ^ l.length * X.space.len) := by
  obtain ⟨_, Y, -, e⟩ := R.exists_word v l
  refine ⟨?_, (sub_le_self _ (e ▸ Y.space.dim_nonneg _)).trans (R.type_le l)⟩
  rw [gauge, ← e, Ops.type_one]; exact sub_nonneg.2 (Y.space.dim_le _)

theorem gauge_three {W : Fin 3 → Ops G V} (v : ∀ i, L.Valid (W i)) {f g} (a : (W 0).IsHom (W 1) .univ f) (b : (W 1).IsHom (W 2) .univ g) (e : Exact f g)
    (o : Surjective g) (l y) : R.gauge L l y (W 1) - R.gauge L l y (W 2) ∈ Set.Icc 0 (R.gauge L l y (W 0)) ∧
      ∀ p, (W 1).IsHom (W 0) .univ p → p ∘ₗ f = 1 → R.gauge L l y (W 0) + R.gauge L l y (W 2) ≤ R.gauge L l y (W 1) := by
  obtain ⟨s, h⟩ := R.exists_runs l W v
  have hom := h.isHom (v _) (v _) a
  have j := (h.isHom (v _) (v _) b).corank_eq (s.onto b.mono o) y
  rw [(s.exact a.mono b.mono e o).linearMap_ker_eq, Mod.dim_sup] at j
  simp only [h.gauge_eq (v _)] at j ⊢
  set I := (s.map 0 1 f).range ⊓ ((s.word 1 (W 1).op .of).act y).range
  refine ⟨⟨by linarith [(s.obj 1).space.dim_mono (K := I) inf_le_left], ?_⟩, fun p c one => ?_⟩
  · have : (s.map 0 1 f).range.map ((s.word 1 (W 1).op .of).act y) ≤ I := le_inf (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨_, hom.act y x⟩) LinearMap.map_le_range
    linarith [hom.corank_le y, (s.obj 1).space.dim_mono this]
  have inv : LeftInverse (s.map 1 0 p) (s.map 0 1 f) := fun x => by rw [← LinearMap.comp_apply, ← s.map_comp a.mono c.mono, one, s.map_id]; rfl
  have : I ≤ ((s.word 0 (W 0).op .of).act y).range.map (s.map 0 1 f) := by
    rintro _ ⟨⟨x, rfl⟩, z, e⟩; exact ⟨x, ⟨_, ((h.isHom (v _) (v _) c).act y z).symm.trans (e ▸ inv x)⟩, rfl⟩
  have dim (U) : (s.obj 1).space.dim (Submodule.map (s.map 0 1 f) U) = (s.obj 0).space.dim U := by simp [Mod.dim_map, LinearMap.ker_eq_bot.2 inv.injective]
  linarith [((s.obj 1).space.dim_mono this).trans_eq (dim _), Submodule.map_top (s.map 0 1 f) ▸ dim ⊤, (s.obj 0).space.dim_top]

theorem gauge_exact (x : L.Valid X) (v : L.Valid Y) (z : L.Valid Z) {f g} (a : X.IsHom Y .univ f) (b : Y.IsHom Z .univ g) (e : Exact f g) (o : Surjective g) (l y) :
    R.gauge L l y Y - R.gauge L l y Z ∈ Set.Icc 0 (R.gauge L l y X) :=
  (R.gauge_three (W := ![X, Y, Z]) (Fin.cases x (Fin.cases v (Fin.cases z nofun))) a b e o l y).1

theorem gauge_split (x : L.Valid X) (v : L.Valid Y) (z : L.Valid Z) {f g p} (a : X.IsHom Y .univ f) (b : Y.IsHom Z .univ g) (e : Exact f g) (o : Surjective g)
    (c : Y.IsHom X .univ p) (one : p ∘ₗ f = 1) (l y) : R.gauge L l y Y = R.gauge L l y X + R.gauge L l y Z :=
  (sub_le_iff_le_add.1 (R.gauge_exact x v z a b e o l y).2).antisymm
    ((R.gauge_three (W := ![X, Y, Z]) (Fin.cases x (Fin.cases v (Fin.cases z nofun))) a b e o l y).2 p c one)

end Rule

end FormsAsCovers.Summit.Far.Words

import Mathlib
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces.SoftComplexes
set_option linter.unusedSectionVars false
variable {Y A B I : Type} [TopologicalSpace Y] [AddCommGroup A] [AddCommGroup B] [Finite I]

theorem meq {S : AddSubgroup A} {a b : A} (h : a ∈ S) (e : a = b := by (try simp only [map_add, map_sub, map_neg, map_zero]) <;> abel) : b ∈ S := e ▸ h

variable (Y A) in
structure Fine where
  d : A →+ A
  C : ℤ → AddSubgroup A
  N : Y → AddSubgroup A
  cut : Set Y → A →+ A
  d_mem : ∀ {k a}, a ∈ C k → d a ∈ C (k + 1)
  d_d : ∀ {k a y}, a ∈ C k → d (d a) ∈ N y
  d_null : ∀ {k a y}, a ∈ C k → a ∈ N y → d a ∈ N y
  supp : ∀ {k a}, a ∈ C k → IsCompact {y | a ∉ N y}
  cut_mem : ∀ {S k a}, a ∈ C k → cut S a ∈ C k
  cut_null : ∀ {S y a}, a ∈ N y → cut S a ∈ N y
  cut_out : ∀ {S y} a, y ∉ closure S → cut S a ∈ N y
  cut_in : ∀ {S y} a, S ∈ 𝓝 y → a - cut S a ∈ N y

namespace Fine
variable (P : Fine Y A) (Q : Fine Y B)
def Cyc (y : Y) (k : ℤ) (a : A) : Prop := a ∈ P.C k ∧ P.d a ∈ P.N y
def Bd (y : Y) (k : ℤ) (a : A) : Prop := ∃ b ∈ P.C (k - 1), a - P.d b ∈ P.N y
def IsGlobalBoundary (k : ℤ) (a : A) : Prop := ∃ b ∈ P.C (k - 1), ∀ y, a - P.d b ∈ P.N y
def From (m : ℤ) : Prop := ∀ j < m, ∀ a ∈ P.C j, a = 0

structure Hom (T : A →+ B) : Prop where
  mem : ∀ {k a}, a ∈ P.C k → T a ∈ Q.C k
  null : ∀ {k a y}, a ∈ P.C k → a ∈ P.N y → T a ∈ Q.N y
  d : ∀ {k a} y, a ∈ P.C k → Q.d (T a) - T (P.d a) ∈ Q.N y

def shift (n : ℤ) : Fine Y A := ⟨P.d, fun k => P.C (k + n), P.N, P.cut, fun h => by rw [add_right_comm]; exact P.d_mem h,
  P.d_d, P.d_null, P.supp, P.cut_mem, P.cut_null, P.cut_out, P.cut_in⟩

theorem hom_id : P.Hom P (.id A) := ⟨id, fun _ h => h, by simp⟩

variable [T3Space Y] (F : I → TopologicalSpace.Closeds Y)

def quot : Fine Y (I → A) where
  d := P.d.compLeft I
  C k := .ofSub {b | ∀ i, b i ∈ P.C k} ⟨0, by simp⟩ fun _ a _ b i => add_mem (a i) (neg_mem (b i))
  N y := .ofSub {b | ∀ i j, y ∈ F i ∧ y ∈ F j → b i - b j ∈ P.N y} ⟨0, by simp⟩ fun _ a _ b i j h => meq (sub_mem (a i j h) (b i j h)) (by dsimp; abel)
  cut S := (P.cut S).compLeft I
  d_mem h i := P.d_mem (h i)
  d_d h i j _ := sub_mem (P.d_d (h i)) (P.d_d (h j))
  d_null h n i j m := meq (P.d_null (sub_mem (h i) (h j)) (n i j m)) (map_sub _ _ _)
  supp h := by
    convert isCompact_iUnion fun i => isCompact_iUnion fun j => (P.supp (sub_mem (h i) (h j))).inter_left ((F i).isClosed.inter (F j).isClosed) using 1
    ext; simp [AddSubgroup.ofSub, and_assoc]
  cut_mem h i := P.cut_mem (h i)
  cut_null n i j m := meq (P.cut_null (n i j m)) (map_sub _ _ _)
  cut_out _ h _ _ _ := sub_mem (P.cut_out _ h) (P.cut_out _ h)
  cut_in _ h _ _ _ := sub_mem (P.cut_in _ h) (P.cut_in _ h)

variable {P Q F} {T : A →+ B} {k m : ℤ} {a b : A} {y : Y}

theorem d_mem' (h : b ∈ P.C (k - 1)) : P.d b ∈ P.C k := by simpa using P.d_mem h

theorem Hom.prim (h : P.Hom Q T) (ha : a ∈ P.C k) (hb : b ∈ P.C (k - 1)) (e : a - P.d b ∈ P.N y) : T a - Q.d (T b) ∈ Q.N y :=
  meq (sub_mem (h.null (sub_mem ha (d_mem' hb)) e) (h.d y hb))

theorem Hom.quot (h : P.Hom Q T) : (P.quot F).Hom (Q.quot F) (T.compLeft I) :=
  ⟨fun c i => h.mem (c i), fun c n i j m => meq (h.null (sub_mem (c i) (c j)) (n i j m)) (map_sub _ _ _), fun y c i j _ => sub_mem (h.d y (c i)) (h.d y (c j))⟩

theorem From.quot (h : P.From m) : (P.quot F).From m := fun j l _ c => funext fun i => h j l _ (c i)

theorem Cyc.diff {b} (h : (P.quot F).Cyc y k b) {i j} (m : y ∈ F i ∧ y ∈ F j) : P.Cyc y k (b i - b j) :=
  ⟨sub_mem (h.1 i) (h.1 j), meq (h.2 i j m) (P.d.map_sub (b i) (b j)).symm⟩

theorem bd_quot {b} : (P.quot F).Bd y k b ↔ ∀ i j, y ∈ F i ∧ y ∈ F j → P.Bd y k (b i - b j) := by
  refine ⟨fun ⟨c, h, e⟩ i j m => ⟨_, sub_mem (h i) (h j), meq (e i j m) (by simp [quot]; abel)⟩, fun h => ?_⟩
  obtain ⟨o, ho⟩ | n := em (∃ o, y ∈ F o)
  · have this i (m : y ∈ F i) : ∃ c : P.C (k - 1), b i - b o - P.d c ∈ P.N y := by simpa [Bd] using h i o ⟨m, ho⟩
    choose! c e using this
    exact ⟨fun i => c i, fun i => (c i).2, fun i j m => meq (sub_mem (e i m.1) (e j m.2)) (by simp [quot]; abel)⟩
  · exact ⟨0, zero_mem _, fun i _ m => (n ⟨i, m.1⟩).elim⟩

theorem glue₂ {U V : Set Y} (hU : IsClosed U) (hV : IsClosed V) (ha : a ∈ P.C k) (hb : b ∈ P.C k) (h : ∀ y ∈ U, y ∈ V → a - b ∈ P.N y) :
    ∃ c ∈ P.C k, (∀ y ∈ U, a - c ∈ P.N y) ∧ ∀ y ∈ V, b - c ∈ P.N y := by
  obtain ⟨S, o, s, t⟩ := ((P.supp (sub_mem ha hb)).inter_right hU).exists_isOpen_closure_subset (hV.isOpen_compl.mem_nhdsSet.2 fun y m v => m.1 (h y m.2 v))
  refine ⟨b + P.cut S (a - b), add_mem hb (P.cut_mem (sub_mem ha hb)), fun y u => ?_, fun y v => meq (neg_mem (P.cut_out (a - b) (t · v)))⟩
  rw [← sub_sub]
  exact (em _).elim (fun n => sub_mem n (P.cut_null n)) fun n => P.cut_in _ (o.mem_nhds (s ⟨n, u⟩))

theorem glue {b} (h : b ∈ (P.quot F).C k) (n : ∀ y, b ∈ (P.quot F).N y) (s : Finset I) : ∃ c ∈ P.C k, ∀ i ∈ s, ∀ y ∈ F i, b i - c ∈ P.N y := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons i s _ ih =>
    obtain ⟨c, hc, e⟩ := ih
    obtain ⟨c', hc', u, v⟩ := glue₂ (F i).isClosed (isClosed_biUnion_finset (s := s) fun j _ => (F j).isClosed) (h i) hc fun y u v => by
      obtain ⟨j, m, v⟩ := mem_iUnion₂.1 v
      exact meq (add_mem (n y i j ⟨u, v⟩) (e j m y v))
    exact ⟨c', hc', (Finset.forall_mem_cons _ _).2 ⟨u, fun j m y h => meq (add_mem (e j m y h) (v y (mem_iUnion₂.2 ⟨j, m, h⟩)))⟩⟩

variable (P F k a) in
structure Prims (b : I → A) : Prop where
  cover : ∀ y, ∃ i, y ∈ F i
  self : a ∈ P.C k
  mem : b ∈ (P.quot F).C (k - 1)
  eq : ∀ i, ∀ y ∈ F i, a - P.d (b i) ∈ P.N y

theorem exists_prims (ha : a ∈ P.C k) (h : ∀ y, P.Bd y k a) : ∃ (I : Type) (_ : Finite I) (F : I → _) (b : _), P.Prims F k a b := by
  choose b hb e using h
  choose F n c s using fun y => exists_mem_nhds_isClosed_subset ((P.supp (sub_mem ha (d_mem' (hb y)))).isClosed.compl_mem_nhds (x := y) (not_not.2 (e y)))
  obtain ⟨t, -, ht⟩ := (P.supp ha).elim_nhds_subcover _ fun y _ => interior_mem_nhds.2 (n y)
  refine ⟨Option t, inferInstance, (·.elim ⟨(⋃ y ∈ t, interior (F y))ᶜ, (isOpen_biUnion fun _ _ => isOpen_interior).isClosed_compl⟩ fun y => ⟨F y, c y⟩),
    (·.elim 0 (b ·)), fun y => ?_, ha, Option.forall.2 ⟨zero_mem _, fun _ => hb _⟩,
    Option.forall.2 ⟨fun y m => by simpa using mt (@ht y) m, fun i y m => of_not_not (s i m)⟩⟩
  by_contra! N
  exact N none fun m => let ⟨i, hi, m⟩ := mem_iUnion₂.1 m; N (some ⟨i, hi⟩) (interior_subset (s := F i) m)

theorem Prims.cyc {b} (h : P.Prims F k a b) (y) : (P.quot F).Cyc y (k - 1) b :=
  ⟨h.mem, fun i j m => meq (sub_mem (h.eq j y m.2) (h.eq i y m.1)) (sub_sub_sub_cancel_left _ _ _)⟩

theorem Prims.map {b} (h : P.Prims F k a b) (t : P.Hom Q T) : Q.Prims F k (T a) (T.compLeft I b) :=
  ⟨h.cover, t.mem h.self, t.quot.mem h.mem, fun i y m => t.prim h.self (h.mem i) (h.eq i y m)⟩

theorem Prims.ex {b} (h : P.Prims F k a b) (e : (P.quot F).IsGlobalBoundary (k - 1) b) : P.IsGlobalBoundary k a := by
  have := Fintype.ofFinite I
  obtain ⟨c, hc, e⟩ := e
  have m := sub_mem h.mem (d_mem' hc)
  obtain ⟨f, hf, e⟩ := glue m e .univ
  exact ⟨f, hf, fun y => (h.cover y).elim fun i hi =>
    meq (add_mem (add_mem (h.eq i y hi) (P.d_d (hc i))) (P.d_null (a := b i - P.d (c i) - f) (sub_mem (m i) hf) (e i (by simp) y hi)))⟩

theorem nilpotent {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {T : ι → A →+ A} (hT : ∀ i, P.Hom P (T i)) (low : P.From m)
    (mono : ∀ y j c, P.Cyc y j c → ∀ i i', i ≤ i' → P.Bd y j (T i c) → P.Bd y j (T i' c))
    (kill : ∀ y, ∀ j ≤ k, ∀ c, P.Cyc y j c → ∃ i, P.Bd y j (T i c)) (n : ℕ) (hn : k < m + n) (ha : a ∈ P.C k) (h : ∀ y, P.Cyc y k a) :
    ∃ l : List ι, l.length = n ∧ P.IsGlobalBoundary k (l.foldr (T · ·) a) := by
  induction n generalizing A k with
  | zero => exact ⟨[], rfl, 0, by simp [low k (by omega) a ha]⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ : ∃ i, {y | a ∉ P.N y} ⊆ {y | P.Bd y k (T i a)} := (P.supp ha).elim_directed_cover _
      (fun i => isOpen_iff_mem_nhds.2 fun y ⟨b, hb, e⟩ =>
        mem_of_superset ((P.supp (sub_mem ((hT i).mem ha) (d_mem' hb))).isClosed.compl_mem_nhds (not_not.2 e)) fun _ e => ⟨b, hb, of_not_not e⟩)
      (fun y _ => mem_iUnion.2 (kill y k le_rfl a (h y))) (Monotone.directed_le fun i j l y => mono y k a (h y) i j l)
    obtain ⟨I, _, F, b, pr⟩ := exists_prims ((hT i).mem ha) fun y => (em (a ∈ P.N y)).elim (fun e => ⟨0, by simpa using (hT i).null ha e⟩) (@hi y)
    obtain ⟨l, len, e⟩ := ih (P := P.quot F) (k := k - 1) (fun i => (hT i).quot) low.quot
      (fun y j c hc i i' l e => by
        simp only [bd_quot, AddMonoidHom.compLeft_apply, Function.comp, ← map_sub] at e ⊢
        exact fun u v m => mono y j _ (hc.diff m) i i' l (e u v m))
      (fun y j l c hc => Eventually.exists (f := atTop) <| by
        simp only [bd_quot, AddMonoidHom.compLeft_apply, Function.comp, ← map_sub, eventually_all]
        exact fun u v m => eventually_atTop.2 ((kill y j (by omega) _ (hc.diff m)).imp fun i e i' l => mono y j _ (hc.diff m) i i' l e))
      (by omega) pr.mem pr.cyc
    refine ⟨l ++ [i], by simpa, Prims.ex ?_ e⟩
    exact l.rec pr fun i _ h => h.map (hT i)

variable (P) in
def Van (j : ℤ) : Prop := ∀ y c, P.Cyc y j c → P.Bd y j c
theorem Van.quot (h : P.Van k) : (P.quot F).Van k := fun y _ c => bd_quot.2 fun _ _ m => h y _ (c.diff m)

theorem lowest (low : P.From m) (van : ∀ j < k, P.Van j) (ha : a ∈ P.C k) (h : ∀ y, P.Bd y k a) : P.IsGlobalBoundary k a := by
  obtain ⟨I, _, F, b, pr⟩ := exists_prims ha h
  obtain ⟨l, -, e⟩ := nilpotent (k := k - 1) (fun _ : ℕ => hom_id _) low.quot (fun _ _ _ _ _ _ _ => id)
    (fun y j l c h => ⟨0, (van j (by omega)).quot y c h⟩) (k - m).toNat (by omega) pr.mem pr.cyc
  exact pr.ex (by simpa using e)

theorem Hom.kills (t : P.Hom Q T) (low : Q.From m) {s : ℤ} (vP : ∀ j > s, P.Van j) (vQ : ∀ j < s, Q.Van j)
    (kill : ∀ y c, P.Cyc y s c → Q.Bd y s (T c)) (hk : s ≤ k) (ha : a ∈ P.C k) (h : ∀ y, P.Cyc y k a) : Q.IsGlobalBoundary k (T a) := by
  induction k, hk using Int.leInduction generalizing A B with
  | base => exact lowest low vQ (t.mem ha) fun y => kill y a (h y)
  | succ k hk ih =>
    obtain ⟨I, _, F, b, pr⟩ := exists_prims ha fun y => vP _ (by omega) y a (h y)
    rw [← add_sub_cancel_right k 1] at ih
    exact (pr.map t).ex (ih t.quot low.quot (fun j l => (vP j l).quot) (fun j l => (vQ j l).quot)
      (fun y c h => bd_quot.2 fun _ _ m => by simpa using kill y _ (h.diff m)) pr.mem pr.cyc)

def Hom.cone (t : P.Hom Q T) : Fine Y (A × B) where
  d := .mk' (fun a => (P.d a.1, T a.1 - Q.d a.2)) (by simp [add_sub_add_comm])
  C k := (P.C k).prod (Q.C (k - 1))
  N y := (P.N y).prod (Q.N y)
  cut S := (P.cut S).prodMap (Q.cut S)
  d_mem h := by rw [add_sub_cancel_right]; exact ⟨P.d_mem h.1, (Q.C _).sub_mem (t.mem h.1) (d_mem' h.2)⟩
  d_d {_ _ y} h := ⟨P.d_d h.1, meq (sub_mem (Q.d_d h.2) (t.d y h.1)) (by simp; abel)⟩
  d_null h n := ⟨P.d_null h.1 n.1, (Q.N _).sub_mem (t.null h.1 n.1) (Q.d_null h.2 n.2)⟩
  supp h := by simpa only [AddSubgroup.mem_prod, not_and_or, setOf_or] using (P.supp h.1).union (Q.supp h.2)
  cut_mem h := ⟨P.cut_mem h.1, Q.cut_mem h.2⟩
  cut_null h := ⟨P.cut_null h.1, Q.cut_null h.2⟩
  cut_out _ h := ⟨P.cut_out _ h, Q.cut_out _ h⟩
  cut_in _ h := ⟨P.cut_in _ h, Q.cut_in _ h⟩

theorem Hom.compare (t : P.Hom Q T) (lP : P.From m) {m'} (lQ : Q.From m') (inj : ∀ y, ∀ j ≤ k, ∀ c, P.Cyc y j c → Q.Bd y j (T c) → P.Bd y j c)
    (surj : ∀ y, ∀ j < k, ∀ e, Q.Cyc y j e → ∃ c, P.Cyc y j c ∧ Q.Bd y j (e - T c)) (ha : a ∈ P.C k) {e} (he : e ∈ Q.C (k - 1))
    (h : ∀ y, P.d a ∈ P.N y ∧ T a - Q.d e ∈ Q.N y) : ∃ b ∈ P.C (k - 1), (∀ y, a - P.d b ∈ P.N y) ∧ Q.IsGlobalBoundary (k - 1) (e - T b) := by
  have van j (l : j ≤ k) : t.cone.Van j := by
    rintro y ⟨a, e⟩ ⟨⟨ha : a ∈ P.C _, he : e ∈ Q.C _⟩, da, de : T a - Q.d e ∈ Q.N y⟩
    obtain ⟨b, hb, e1⟩ := inj y j l a ⟨ha, da⟩ ⟨e, he, de⟩
    obtain ⟨c, hc, f, hf, e2⟩ := surj y (j - 1) (by omega) (e - T b) ⟨sub_mem he (t.mem hb), meq (sub_mem (t.prim ha hb e1) de)⟩
    exact ⟨(b + c, -f), ⟨add_mem hb hc.1, (Q.C _).neg_mem hf⟩, meq (sub_mem e1 hc.2) (by simp [cone]; abel), meq e2 (by simp [cone]; abel)⟩
  obtain ⟨b, hb, n⟩ := lowest (P := t.cone) (k := k) (m := min m m') (a := (a, e)) (fun j l a h => Prod.ext (lP j (by omega) _ h.1) (lQ (j - 1) (by omega) _ h.2))
    (fun j l => van j l.le) ⟨ha, he⟩ fun y => van k le_rfl y _ ⟨⟨ha, he⟩, h y⟩
  exact ⟨b.1, hb.1, fun y => (n y).1, -b.2, (Q.C _).neg_mem hb.2, fun y => meq (n y).2 (by simp [cone]; abel)⟩

end Fine
end ArtinSoluble.L.BerkovichSpaces.SoftComplexes

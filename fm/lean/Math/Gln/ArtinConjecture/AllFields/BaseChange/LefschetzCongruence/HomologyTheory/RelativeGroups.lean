import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.HomologyTheories.Defs
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.Tr.CellularHomologyTheory
open CategoryTheory Limits Simplicial SSet Function

variable {p : ℕ} [Fact p.Prime] (h : HomologyTheory p) {X Y Z W : SSet.{0}} {i : ℤ}

theorem mm (f : X ⟶ Y) (g : Y ⟶ Z) (x) : (h.H i).map g ((h.H i).map f x) = (h.H i).map (f ≫ g) x := by simp
theorem m1 (x) : (h.H i).map (𝟙 X) x = x := by simp
theorem hext {f g : X ⟶ Y} (e : ∀ n x, f.app n x = g.app n x) : f = g := by ext n x; exact e n x
theorem mono_of {f : X ⟶ Y} (e : ∀ n, Injective (f.app n)) : Mono f := (NatTrans.mono_iff_mono_app f).2 fun n => (mono_iff_injective _).2 (e n)

section
variable {J : Type} [Preorder J] [IsDirectedOrder J] [Nonempty J] {A : J → X.Subcomplex} (hA : Monotone A) (c : ∀ n x, ∃ j, x ∈ (A j).obj n)
def unionCocone : Cocone (hA.functor ⋙ Subcomplex.toSSetFunctor) := ⟨X, ⟨fun j => (A j).ι, fun _ _ _ => rfl⟩⟩
def isColimitUnion (i) : IsColimit ((h.H i).mapCocone (unionCocone hA)) :=
  have := h.finitary i
  isColimitOfPreserves _ <| evaluationJointlyReflectsColimits _ fun n => Types.FilteredColimit.isColimitOf _ _
    (fun x => let ⟨j, m⟩ := c n x; ⟨j, ⟨x, m⟩, rfl⟩) fun a b _ _ e => let ⟨k, u, v⟩ := exists_ge_ge a b; ⟨k, u.hom, v.hom, Subtype.ext e⟩
include hA c
theorem union_surj (x : (h.H i).obj X) : ∃ j y, (h.H i).map (A j).ι y = x := Concrete.isColimit_exists_rep _ (isColimitUnion h hA c i) x
theorem union_zero (j) (x) (e : (h.H i).map (A j).ι x = 0) : ∃ k, ∃ l : A j ≤ A k, (h.H i).map (Subcomplex.homOfLE l) x = 0 := by
  obtain ⟨k, f, g, e⟩ := Concrete.isColimit_exists_of_rep_eq (i := j) (j := j) _ (isColimitUnion h hA c i) x 0 (e.trans (map_zero _).symm)
  exact ⟨k, hA f.le, e.trans (map_zero _)⟩
end

theorem pushout_of {l : X ⟶ Y} {t : X ⟶ Z} {b : Y ⟶ W} {r : Z ⟶ W} (w : ∀ n x, r.app n (t.app n x) = b.app n (l.app n x))
    (hl : ∀ n, Injective (l.app n)) (hr : ∀ n, Injective (r.app n)) (h1 : ∀ n z y, r.app n z = b.app n y → ∃ x, t.app n x = z ∧ l.app n x = y)
    (h2 : ∀ n w, (∃ z, r.app n z = w) ∨ ∃ y, b.app n y = w) (h3 : ∀ n y y', (¬ ∃ x, l.app n x = y) → b.app n y = b.app n y' → y = y') : IsPushout l t b r := by
  refine IsPushout.flip ⟨⟨hext w⟩, ⟨evaluationJointlyReflectsColimits _ fun n => (isColimitMapCoconePushoutCoconeEquiv _ _).2 (IsPushout.isColimit ?_)⟩⟩
  have := (mono_iff_injective _).2 (hr n)
  exact Types.isPushout_of_isPullback_of_mono' (r := r.app n) ((Types.isPullback_iff ..).2 ⟨by ext x; exact w n x, fun _ _ e => hl n e.2, h1 n⟩)
    (Set.eq_univ_of_forall (h2 n)) fun _ _ a _ => h3 n _ _ a

def π (X : SSet.{0}) : X ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from X
theorem π_ext (f g : X ⟶ Δ[0]) : f = g := stdSimplex.isTerminalObj₀.hom_ext _ _
theorem π_map (f : X ⟶ Y) (x) : (h.H i).map (π Y) ((h.H i).map f x) = (h.H i).map (π X) x := by rw [mm, π_ext (f ≫ _) (π X)]
theorem π_pt (x) : (h.H i).map (π Δ[0]) x = x := by rw [π_ext (π _) (𝟙 _), m1]
theorem pt_eq {n} (a b : (Δ[0] : SSet.{0}).obj n) : a = b := stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

structure Pair where
  Y : SSet.{0}
  B : Y.Subcomplex
  A : Y.Subcomplex

structure Hom (P R : Pair) where
  f : P.Y ⟶ R.Y
  hB : P.B ≤ R.B.preimage f
  hA : P.A ≤ R.A.preimage f

variable {P R S T : Pair} {n k : SimplexCategoryᵒᵖ} {A B C D : Y.Subcomplex}
def Hom.comp (a : Hom P R) (b : Hom R S) : Hom P S := ⟨a.f ≫ b.f, fun n _ m => b.hB n (a.hB n m), fun n _ m => b.hA n (a.hA n m)⟩
def inc (a : B ≤ C) (b : A ≤ D) : Hom ⟨Y, B, A⟩ ⟨Y, C, D⟩ := ⟨𝟙 Y, a, b⟩

abbrev Pair.O (P : Pair) (n) := Option {x // x ∈ P.B.obj n ∧ x ∉ P.A.obj n}
open Classical in
def Pair.cl (P : Pair) (x : P.Y.obj n) : P.O n := if m : _ then some ⟨x, m⟩ else none
theorem cl_none {x} (m : x ∈ P.B.obj n) : P.cl x = none ↔ x ∈ P.A.obj n := by simp [Pair.cl, m]
theorem cl_some {x : P.Y.obj n} {y} : P.cl x = some y ↔ x = y.1 :=
  ⟨fun e => by unfold Pair.cl at e; split_ifs at e; cases e; rfl, fun e => e ▸ dif_pos y.2⟩
theorem cl_inj {x y} (a : x ∈ P.B.obj n) (b : P.cl x ≠ none) (e : P.cl x = P.cl y) : x = y :=
  (cl_some.1 (e.symm.trans (dif_pos ⟨a, mt (cl_none a).2 b⟩))).symm
def om (P R : Pair) (φ : P.Y.obj n → R.Y.obj k) (o : P.O n) : R.O k := o.bind fun x => R.cl (φ x.1)
theorem om_cl_eq_cl_apply {φ : P.Y.obj n → R.Y.obj k} {x} (m : x ∈ P.B.obj n) (a : x ∈ P.A.obj n → φ x ∈ R.A.obj k) : om P R φ (P.cl x) = R.cl (φ x) := by
  by_cases c : x ∈ P.A.obj n
  · rw [(cl_none m).2 c]; simp [om, Pair.cl, a c]
  · rw [Pair.cl, dif_pos ⟨m, c⟩]; rfl

def Pair.Q (P : Pair) : SSet.{0} where
  obj := P.O
  map α := ↾om P P (P.Y.map α)
  map_id n := ConcreteCategory.hom_ext _ _ fun o => match o with
    | none => rfl
    | some x => cl_some.2 (by simp)
  map_comp α β := ConcreteCategory.hom_ext _ _ fun o => match o with
    | none => rfl
    | some x => ((om_cl_eq_cl_apply (R := P) (φ := P.Y.map β) (P.B.map α x.2.1) fun m => P.A.map β m).trans (congrArg P.cl (by simp))).symm
def Hom.Q (a : Hom P R) : P.Q ⟶ R.Q where
  app n := ↾om P R (a.f.app n)
  naturality n k α := ConcreteCategory.hom_ext _ _ fun o => match o with
    | none => rfl
    | some x => (om_cl_eq_cl_apply (φ := a.f.app k) (P.B.map α x.2.1) fun m => a.hA k m).trans <| (congrArg R.cl (ConcreteCategory.congr_hom (a.f.naturality α) x.1)).trans
      (om_cl_eq_cl_apply (P := R) (φ := R.Y.map α) (a.hB n x.2.1) fun m => R.A.map α m).symm
def Pair.base (P : Pair) : Δ[0] ⟶ P.Q := ⟨fun _ => ↾fun _ => none, fun _ _ _ => rfl⟩
theorem Q_comp (a : Hom P R) (b : Hom R S) : a.Q ≫ b.Q = (a.comp b).Q := hext fun n o => match o with
  | none => rfl
  | some x => om_cl_eq_cl_apply (P := R) (φ := b.f.app n) (a.hB n x.2.1) fun m => b.hA n m

theorem Q_inj (a : Hom P R) (h1 : ∀ x ∈ P.B.obj n \ P.A.obj n, a.f.app n x ∉ R.A.obj n) (h2 : Set.InjOn (a.f.app n) (P.B.obj n \ P.A.obj n)) :
    Injective (a.Q.app n) := by
  have k (x) : a.Q.app n (some x) ≠ none := mt (cl_none (P := R) (a.hB n x.2.1)).1 (h1 _ x.2)
  rintro (_ | x) (_ | y) e
  exacts [rfl, (k y e.symm).elim, (k x e).elim, congrArg some (Subtype.ext (h2 x.2 y.2 (cl_inj (P := R) (a.hB n x.2.1) (k x) e)))]

def G (i : ℤ) (P : Pair) : Type := LinearMap.ker ((h.H i).map (π P.Q)).hom
instance : AddCommGroup (G h i P) := inferInstanceAs (AddCommGroup (LinearMap.ker _))
variable {h}
def Hom.m (a : Hom P R) : G h i P →+ G h i R :=
  .mk' (fun x => ⟨(h.H i).map a.Q x.1, (π_map h _ _).trans x.2⟩) fun x y => Subtype.ext (map_add ((h.H i).map a.Q).hom x.1 y.1)
theorem m_m (a : Hom P R) (b : Hom R S) (x : G h i P) : b.m (a.m x) = (a.comp b).m x := Subtype.ext ((mm h _ _ _).trans (by rw [Q_comp]; rfl))
theorem m_congr {a b : Hom P R} (e : a.f = b.f) (x : G h i P) : a.m x = b.m x := by cases a; cases b; cases e; rfl
theorem m_id {a : Hom P P} (e : a.f = 𝟙 _) (x : G h i P) : a.m x = x := by
  have : a.Q = 𝟙 _ := hext fun n o => match o with
    | none => rfl
    | some x => cl_some.2 (by rw [e]; rfl)
  exact Subtype.ext (show (h.H i).map a.Q x.1 = _ by rw [this, m1])
theorem m_zero {a : Hom P R} (e : P.B ≤ R.A.preimage a.f) (x : G h i P) : a.m x = 0 := by
  have : a.Q = π _ ≫ R.base := hext fun n o => match o with
    | none => rfl
    | some x => (cl_none (P := R) (a.hB n x.2.1)).2 (e n x.2.1)
  exact Subtype.ext (show (h.H i).map a.Q x.1 = 0 by rw [this, ← mm, show (h.H i).map (π _) x.1 = 0 from x.2, map_zero])
theorem G_zero (e : P.B ≤ P.A) (x : G h i P) : x = 0 := (m_id (a := inc le_rfl le_rfl) rfl x).symm.trans (m_zero e x)
theorem G_torsion (x : G h i P) : ∃ a : ℕ, p ^ a • x = 0 := (h.torsion i _ x.1).imp fun _ => Subtype.ext
theorem m_lift {a : Hom P R} {x : G h i R} {y} (e : (h.H i).map a.Q y = x.1) : ∃ y, a.m y = x :=
  ⟨⟨y, (π_map h a.Q y).symm.trans (e ▸ x.2)⟩, Subtype.ext e⟩

theorem G_union {J : Type} [Preorder J] [IsDirectedOrder J] [Nonempty J] {U : J → Y.Subcomplex} (hU : Monotone U) (le : ∀ j, U j ≤ B)
    (c : B ≤ ⨆ j, U j) (x : G h i ⟨Y, B, A⟩) : ∃ j y, (inc (le j) le_rfl).m y = x := by
  obtain ⟨j, y, e⟩ := union_surj h (A := fun j => Subcomplex.range (inc (le j) (le_refl A)).Q) (by
    rintro a b l n _ ⟨_ | x, rfl⟩
    exacts [⟨none, rfl⟩, ⟨some ⟨x.1, hU l n x.2.1, x.2.2⟩, rfl⟩]) (by
    rintro n (_ | x)
    · exact ⟨Classical.arbitrary _, none, rfl⟩
    · obtain ⟨j, m⟩ : ∃ j, x.1 ∈ (U j).obj n := by simpa using c n x.2.1
      exact ⟨j, some ⟨x.1, m, x.2.2⟩, cl_some.2 rfl⟩) x.1
  have := mono_of fun n => Q_inj (n := n) (inc (le j) (le_refl A)) (fun _ m => m.2) fun _ _ _ _ e => e
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso ((h.H i).map (Subcomplex.toRange (inc (le j) (le_refl A)).Q))).2 y
  exact ⟨j, m_lift ((mm h _ _ y).symm.trans e)⟩

structure Seq (a : Hom P R) (D : R.Y.Subcomplex) : Prop where
  le : R.A ≤ D
  bij : ∀ n, Set.BijOn (a.f.app n) (P.B.obj n \ P.A.obj n) ((R.B.obj n \ R.A.obj n) ∩ D.obj n)

theorem seq_inc (a : B ≤ C) (b : A ≤ D) (c : B ≤ D) (d : D ≤ A ⊔ B) : Seq (inc a (le_refl A)) D :=
  ⟨b, fun n => ⟨fun _ m => ⟨⟨a n m.1, m.2⟩, c n m.1⟩, fun _ _ _ _ e => e, fun x m => ⟨x, ⟨(d n m.2).resolve_left m.1.2, m.1.2⟩, rfl⟩⟩⟩
theorem triple (b : A ≤ B) (a : B ≤ C) : Seq (inc a (le_refl A)) B := seq_inc a b le_rfl le_sup_right

namespace Seq
variable {a : Hom P R} {D : R.Y.Subcomplex} (s : Seq a D)
include s
abbrev pr : Hom R ⟨R.Y, R.B, D⟩ := inc le_rfl s.le
theorem inj (n) : Injective (a.Q.app n) := Q_inj a (fun _ m => ((s.bij n).1 m).1.2) (s.bij n).2.1
theorem isPushout : IsPushout a.Q (π _) s.pr.Q (Pair.base _) := by
  have k (n y) (e : s.pr.Q.app n y = none) : ∃ x, a.Q.app n x = y := by
    rcases y with _ | y
    · exact ⟨none, rfl⟩
    · obtain ⟨x, m, e⟩ := (s.bij n).2.2 ⟨y.2, (cl_none (P := ⟨R.Y, R.B, D⟩) y.2.1).1 e⟩
      exact ⟨some ⟨x, m⟩, cl_some.2 e⟩
  refine pushout_of (fun n x => ?_) s.inj (fun _ _ _ _ => pt_eq _ _) (fun n _ y e => (k n y e.symm).imp fun _ e => ⟨pt_eq _ _, e⟩) ?_ fun n y z m e => ?_
  · change _ = (a.Q ≫ s.pr.Q).app n x
    rw [Q_comp]
    rcases x with _ | x
    exacts [rfl, ((cl_none (P := ⟨R.Y, R.B, D⟩) (a.hB n x.2.1)).2 ((s.bij n).1 x.2).2).symm]
  · rintro n (_ | x)
    exacts [.inl ⟨stdSimplex.const 0 0 n, rfl⟩, .inr ⟨some ⟨x.1, x.2.1, fun m => x.2.2 (s.le n m)⟩, cl_some.2 rfl⟩]
  · replace m := mt (k n y) m
    rcases y with _ | y
    · exact (m rfl).elim
    rcases z with _ | z
    · exact (m e).elim
    exact congrArg some (Subtype.ext (cl_inj (P := ⟨R.Y, R.B, D⟩) y.2.1 m e))

def d : G h (i + 1) ⟨R.Y, R.B, D⟩ →+ G h i P :=
  haveI := mono_of s.inj
  .mk' (fun x => ⟨h.δ s.isPushout i x.1, ((h.exact₁ s.isPushout i _).2 ⟨_, rfl⟩).2⟩) fun x y => Subtype.ext (map_add (h.δ s.isPushout i).hom x.1 y.1)
theorem m_d (x : G h (i + 1) _) : a.m (s.d x) = 0 := have := mono_of s.inj; Subtype.ext ((h.exact₁ s.isPushout i _).2 ⟨_, rfl⟩).1
theorem d_m (x : G h (i + 1) _) : s.d (s.pr.m x) = 0 :=
  have := mono_of s.inj; Subtype.ext ((h.exact₃ s.isPushout i _).2 ⟨x.1, 0, by rw [map_zero, add_zero]; rfl⟩)
theorem ex₁ (x : G h i P) (e : a.m x = 0) : ∃ y, s.d y = x := by
  have := mono_of s.inj
  obtain ⟨w, e⟩ := (h.exact₁ s.isPushout i x.1).1 ⟨congrArg Subtype.val e, x.2⟩
  refine ⟨⟨w - (h.H _).map (Pair.base _) ((h.H _).map (π _) w), ?_⟩, Subtype.ext ?_⟩
  · change (h.H _).map (π _) _ = 0
    rw [map_sub, π_map, π_pt, sub_self]
  · change h.δ s.isPushout i (_ - _) = _
    rw [map_sub, e, sub_eq_self]; exact (h.exact₃ s.isPushout i _).2 ⟨0, _, by rw [map_zero, zero_add]⟩
theorem ex₂ (x : G h i R) (e : s.pr.m x = 0) : ∃ y, a.m y = x :=
  have := mono_of s.inj
  let ⟨_, e, _⟩ := h.exact₂ s.isPushout i x.1 0 ((congrArg Subtype.val e).trans (map_zero _).symm); m_lift e
theorem ex₃ (x : G h (i + 1) _) (e : s.d x = 0) : ∃ y, s.pr.m y = x :=
  have := mono_of s.inj
  let ⟨y, z, e⟩ := (h.exact₃ s.isPushout i x.1).1 (congrArg Subtype.val e)
  m_lift (y := y + (h.H _).map R.base z) (by rw [map_add, mm]; exact e)
theorem natural {b : Hom S T} {E : T.Y.Subcomplex} (t : Seq b E) (u : Hom P S) (w : Hom ⟨R.Y, R.B, D⟩ ⟨T.Y, T.B, E⟩) (le : R.A ≤ T.A.preimage w.f)
    (e : a.f ≫ w.f = u.f ≫ b.f) (x : G h (i + 1) _) : t.d (w.m x) = u.m (s.d x) :=
  have := mono_of s.inj; have := mono_of t.inj
  Subtype.ext (ConcreteCategory.congr_hom (h.δ_natural s.isPushout t.isPushout u.Q (Hom.Q ⟨w.f, w.hB, le⟩) (𝟙 _) w.Q
    (by simp only [Q_comp, Hom.comp, e]) (π_ext _ _) (by rw [Q_comp, Q_comp]; rfl) rfl i) x.1).symm
theorem excision (e : R.B ≤ D) : Bijective (a.m (h := h) (i := i)) :=
  ⟨(injective_iff_map_eq_zero _).2 fun x z => by obtain ⟨y, rfl⟩ := s.ex₁ x z; rw [G_zero e y, map_zero], fun x => s.ex₂ x (G_zero e _)⟩
theorem zero (b : ∀ i, Bijective (a.m (h := h) (i := i))) (x : G h i ⟨R.Y, R.B, D⟩) : x = 0 := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
  obtain ⟨y, rfl⟩ := s.ex₃ x ((b _).1 (by rw [s.m_d, map_zero]))
  obtain ⟨y, rfl⟩ := (b _).2 y
  refine Subtype.ext ((mm h _ _ _).trans ?_)
  rw [s.isPushout.w, ← mm, show (h.H _).map (π _) y.1 = 0 from y.2]; exact map_zero _
end Seq

abbrev abs (X : SSet.{0}) : Pair := ⟨X, ⊤, ⊥⟩
def ofAbs (P : Pair) (f : X ⟶ P.Y) (le : Subcomplex.range f ≤ P.B) : Hom (abs X) P := ⟨f, fun n x _ => le n ⟨x, rfl⟩, bot_le⟩
def plus (X : SSet.{0}) : X ⟶ (abs X).Q := ⟨fun _ => ↾fun x => some ⟨x, trivial, id⟩, fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => (cl_some.2 rfl).symm⟩
def toG : (h.H i).obj X →+ G h i (abs X) :=
  (((h.H i).map (plus X)).hom - ((h.H i).map (π X ≫ Pair.base _)).hom).codRestrict (LinearMap.ker ((h.H i).map (π (abs X).Q)).hom)
    (fun x => (map_sub _ _ _).trans (sub_eq_zero.2 ((π_map h _ x).trans (π_map h _ x).symm))) |>.toAddMonoidHom
theorem toG_val (x : (h.H i).obj X) : (toG x).1 = (h.H i).map (plus X) x - (h.H i).map (π X ≫ Pair.base _) x := rfl
theorem toG_map (f : X ⟶ Y) (x : (h.H i).obj X) : toG ((h.H i).map f x) = (ofAbs (abs Y) f le_top).m (toG x) := Subtype.ext <| by
  change _ = (h.H i).map _ (toG x).1
  rw [toG_val, toG_val, map_sub, mm, mm, mm, mm, show plus X ≫ (ofAbs (abs Y) f le_top).Q = f ≫ plus Y from hext fun _ _ => cl_some.2 rfl]; rfl
theorem toG_bijective : Bijective (toG (h := h) (i := i) (X := X)) := by
  have s : IsPushout (⊥ : X.Subcomplex).ι (π _) (plus X) (Pair.base _) := pushout_of (fun _ x => x.2.elim) (fun _ x => x.2.elim) (fun _ _ _ _ => pt_eq _ _)
    (fun _ _ _ e => nomatch (e : none = some _)) (by rintro n (_ | x); exacts [.inl ⟨stdSimplex.const 0 0 n, rfl⟩, .inr ⟨x.1, rfl⟩])
    fun _ _ _ _ e => congrArg Subtype.val (Option.some.inj e)
  have z {i} (x : (h.H i).obj (⊥ : X.Subcomplex).toSSet) : x = 0 :=
    ((h.H i).mapIso (Subcomplex.isInitialBot.uniqueUpToIso initialIsInitial)).toLinearEquiv.injective ((h.empty i).elim _ _)
  refine ⟨(injective_iff_map_eq_zero _).2 fun x e => ?_, fun x => ?_⟩
  · obtain ⟨y, rfl, -⟩ := h.exact₂ s i x _ ((sub_eq_zero.1 (congrArg Subtype.val e)).trans (mm h _ _ x).symm)
    rw [z y]; exact map_zero _
  · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
    obtain ⟨y, w, e⟩ := (h.exact₃ s i x.1).1 (z _)
    have k : (h.H _).map (π _) x.1 = 0 := x.2
    rw [← e, map_add, π_map, π_map, π_pt] at k
    exact ⟨y, Subtype.ext (by rw [toG_val, ← mm, eq_neg_of_add_eq_zero_left k, map_neg, sub_neg_eq_add, e])⟩
theorem seq_mono (f : X ⟶ Y) [Mono f] (le : Subcomplex.range f ≤ B) : Seq (ofAbs ⟨Y, B, ⊥⟩ f le) (Subcomplex.range f) :=
  ⟨bot_le, fun n => ⟨fun x _ => ⟨⟨le n ⟨x, rfl⟩, id⟩, x, rfl⟩, (injective_of_mono (f.app n)).injOn, fun _ ⟨_, x, e⟩ => ⟨x, ⟨trivial, id⟩, e⟩⟩⟩

end ArtinAllFields.Tr.CellularHomologyTheory

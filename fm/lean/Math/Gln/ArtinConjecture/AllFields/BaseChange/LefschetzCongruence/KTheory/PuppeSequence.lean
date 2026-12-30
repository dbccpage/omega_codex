import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.GluingSquares
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinAllFields.ComplexKTheory.KTheoryExactness
open Function Set unitInterval

structure RelHomeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (A : Set X) (B : Set Y) : Prop where
  closed : IsClosed B
  mem : ∀ x, f x ∈ B → x ∈ A
  inj : ∀ x y, x ∉ A → f x = f y → x = y
  surj : ∀ y ∉ B, ∃ x, f x = y

structure PairTheory where
  H : ∀ {X : Type} [TopologicalSpace X], Set X → Type
  [group : ∀ {X : Type} [TopologicalSpace X] (A : Set X), AddCommGroup (H A)]
  map : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (A B), MapsTo f A B → H B →+ H A
  map_id : ∀ {X : Type} [TopologicalSpace X] {A : Set X} x, map (.id X) A A (fun _ h => h) x = x
  map_map : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {f : C(X, Y)} {g : C(Y, Z)} {A B C hf hg} x,
    map f A B hf (map g B C hg x) = map (g.comp f) A C (hg.comp hf) x
  zero : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)} {A B hf y}, (∀ x, f x ∈ B) → map f A B hf y = 0
  homotopy : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] {A B} (F : C(I × X, Y))
    (h : ∀ t, MapsTo (F.curry t) A B) s t y, map (F.curry s) A B (h s) y = map (F.curry t) A B (h t) y
  excision : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y] [T2Space Y]
    {f : C(X, Y)} {A B hf}, RelHomeo f A B → Bijective (map f A B hf)
  extend : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y] [T2Space Y]
    (f : C(X, Y)) (A A' B B') (hA : MapsTo (ContinuousMap.id X) A A') (hB : MapsTo (ContinuousMap.id Y) B B') (hf hf'),
    Injective f → IsClosed B → (∀ x, f x ∈ B → x ∈ A) → (∀ y ∈ B', y ∉ B → ∃ x ∈ A', f x = y) →
    ∀ y z, map f A B hf y = map (.id X) A A' hA z → ∃ w, map (.id Y) B B' hB w = y ∧ map f A' B' hf' w = z

attribute [instance] PairTheory.group

variable {X Y Z X' Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace X'] [TopologicalSpace Y']

def bd (A : Set X) : Set (I × X) := {z | (z.1 = 0 ∨ z.1 = 1) ∨ z.2 ∈ A}

def cylinderMap₂ (f : C(X, Y)) : C(I × X, I × Y) := ⟨fun z => (z.1, f z.2), by fun_prop⟩

theorem closed_level (t : I) : IsClosed {z : I × X | z.1 = t} := isClosed_eq continuous_fst continuous_const

theorem closed_bd {A : Set X} (h : IsClosed A) : IsClosed (bd A) :=
  ((closed_level 0).union (closed_level 1)).union (h.preimage continuous_snd)

theorem mapsTo_bd {f : C(X, Y)} {A B} (h : MapsTo f A B) : MapsTo (cylinderMap₂ f) (bd A) (bd B) := fun _ => Or.imp_right fun k => h k

abbrev Cone (f : C(X, Y)) := {z : I × Y // z.1 = 0 ∨ z.2 ∈ range f}

instance [CompactSpace X] [CompactSpace Y] [T2Space Y] (f : C(X, Y)) : CompactSpace (Cone f) :=
  isCompact_iff_compactSpace.1 ((closed_level 0).union ((isCompact_range f.continuous).isClosed.preimage continuous_snd)).isCompact

namespace Cone
variable (f : C(X, Y))
def tip : Set (Cone f) := {z | z.1.1 = 1}
def ends : Set (Cone f) := {z | z.1.1 = 0 ∨ z.1.1 = 1}
def side : C(I × X, Cone f) := ⟨fun z => ⟨(z.1, f z.2), .inr ⟨_, rfl⟩⟩, by fun_prop⟩
def base : C(Y, Cone f) := ⟨fun y => ⟨(0, y), .inl rfl⟩, by fun_prop⟩
def proj : C(Cone f, Y) := ⟨fun z => z.1.2, by fun_prop⟩
def incl : C(Cone f, I × Y) := ⟨Subtype.val, by fun_prop⟩
theorem isClosed_tip : IsClosed (tip f) := (closed_level 1).preimage continuous_subtype_val
theorem closed_ends : IsClosed (ends f) := ((closed_level 0).union (closed_level 1)).preimage continuous_subtype_val
theorem side_inj (hf : Injective f) : Injective (side f) := fun _ _ h =>
  Prod.ext (congrArg (·.1.1) h) (hf (congrArg (·.1.2) h))
end Cone

namespace PairTheory
open Cone
variable (T : PairTheory)

def loop : PairTheory where
  H A := T.H (bd A)
  map f A B h := T.map (cylinderMap₂ f) _ _ (mapsTo_bd h)
  map_id := T.map_id
  map_map x := T.map_map x
  zero h := T.zero fun z => .inr (h z.2)
  homotopy {X Y _ _ _ A B} F h s t y := T.homotopy (A := bd A) (B := bd B) ⟨fun z : I × I × X => (z.2.1, F (z.1, z.2.2)), by fun_prop⟩ (fun t => mapsTo_bd (h t)) s t y
  excision h := T.excision ⟨closed_bd h.closed, fun _ => Or.imp_right (h.mem _),
    fun x y hx e => Prod.ext (congrArg (·.1) e :) (h.inj _ _ (fun k => hx (.inr k)) (congrArg (·.2) e)),
    fun y hy => let ⟨x, hx⟩ := h.surj y.2 fun k => hy (.inr k); ⟨(y.1, x), Prod.ext rfl hx⟩⟩
  extend f A A' B B' hA hB hf hf' h1 h2 h3 h4 := T.extend (cylinderMap₂ f) _ _ _ _ (mapsTo_bd hA) (mapsTo_bd hB) (mapsTo_bd hf) (mapsTo_bd hf')
    (injective_id.prodMap h1) (closed_bd h2) (fun _ => Or.imp_right (h3 _)) fun y hy hn =>
      let ⟨x, hx, e⟩ := h4 y.2 (Or.resolve_left hy fun k => hn (.inl k)) fun k => hn (.inr k); ⟨(y.1, x), .inr hx, Prod.ext rfl e⟩

variable (X) in
abbrev Abs := T.H (∅ : Set X)

abbrev out (f : C(X, Y)) {B : Set Y} : T.H B →+ T.Abs X := T.map f ∅ B (mapsTo_empty _ _)

theorem out_map (f : C(X, Y)) (g : C(Y, Z)) {B C h} (z) : T.out f (T.map g B C h z) = T.out (g.comp f) z := T.map_map z

theorem map_congr {f g : C(X, Y)} {A B hf hg y} (h : ∀ x, f x = g x) : T.map f A B hf y = T.map g A B hg y := by
  obtain rfl := ContinuousMap.ext h; rfl

theorem square {f : C(X, Y)} {g : C(Y, Z)} {f' : C(X, Y')} {g' : C(Y', Z)} {A B B' C hf hg hf' hg' z} (h : ∀ x, g (f x) = g' (f' x)) :
    T.map f A B hf (T.map g B C hg z) = T.map f' A B' hf' (T.map g' B' C hg' z) := by
  rw [T.map_map, T.map_map]; exact T.map_congr h

theorem eq_zero {A : Set X} (h : ∀ x, x ∈ A) (y : T.H A) : y = 0 := (T.map_id y).symm.trans (T.zero h)

variable [CompactSpace X]

theorem homotopic {f g : C(X, Y)} (h : f.Homotopic g) (y : T.Abs Y) : T.out f y = T.out g y := by
  obtain ⟨F⟩ := h
  exact ((T.map_congr F.apply_zero).symm.trans (T.homotopy F.toContinuousMap (fun _ => mapsTo_empty _ _) 0 1 y)).trans
    (T.map_congr F.apply_one)

theorem null {A : Set X} (y : T.H A) (F : C(I × X, X)) (s t : I) (h : ∀ t, ∀ x ∈ A, F (t, x) ∈ A) (hs : ∀ x, F (s, x) = x)
    (ht : ∀ x, F (t, x) ∈ A) : y = 0 :=
  ((T.map_congr (f := F.curry s) (g := .id X) hs).trans (T.map_id y)).symm.trans ((T.homotopy F h s t y).trans (T.zero ht))

theorem null_cone (y : T.H {z : I × X | z.1 = 1}) : y = 0 :=
  T.null y ⟨fun z => (max z.1 z.2.1, z.2.2), by fun_prop⟩ 0 1 (by simp +contextual [le_one']) (by simp) (by simp [le_one'])

variable [CompactSpace Y] [T2Space Y] [CompactSpace X'] [CompactSpace Y'] [T2Space Y'] (f : C(X, Y))

theorem triple (A : Set X) (B B' : Set Y) (hB : MapsTo (ContinuousMap.id Y) B B') (hf : Injective f) (hc : IsClosed B) (h1 : ∀ x, f x ∈ B ↔ x ∈ A)
    (h2 : ∀ x, f x ∈ B') (h3 : ∀ y ∈ B', y ∉ B → ∃ x, f x = y) (y) (h : T.map f A B (fun x => (h1 x).2) y = 0) :
    ∃ w, T.map (.id Y) B B' hB w = y := by
  obtain ⟨w, hw, -⟩ := T.extend f A univ B B' (fun _ _ => trivial) hB (fun x => (h1 x).2) (fun x _ => h2 x) hf hc (fun x => (h1 x).1)
    (by simpa using h3) y 0 (by rw [h, map_zero])
  exact ⟨w, hw⟩

theorem exists_rel (hf : Injective f) (y : T.Abs Y) (h : T.out f y = 0) : ∃ w : T.H (range f), T.out (.id Y) w = y :=
  T.triple f ∅ ∅ (range f) _ hf isClosed_empty (by simp) (by simp) (fun _ h _ => h) y h

def α : T.H (ends f) →+ T.loop.Abs X := T.map (side f) (bd ∅) (ends f) fun _ h => Or.resolve_right h id
abbrev β : T.H (ends f) →+ T.H (tip f) := T.map (.id _) _ _ fun _ h => .inr h
theorem mapsTo_proj : MapsTo (proj f) (tip f) (range f) := fun z h => z.2.resolve_left fun k => zero_ne_one (k.symm.trans h)
abbrev γ : T.H (range f) →+ T.H (tip f) := T.map (proj f) _ _ (mapsTo_proj f)

variable {f} (hf : Injective f)
include hf

theorem α_bij : Bijective (T.α f) := by
  refine T.excision ⟨closed_ends f, fun _ h => .inl h, fun _ _ _ h => side_inj f hf h, ?_⟩
  rintro ⟨⟨t, y⟩, h | ⟨x, rfl : f x = y⟩⟩ k
  exacts [(k (.inl h)).elim, ⟨(t, x), rfl⟩]

theorem γ_bij : Bijective (T.γ f) := by
  have hc := (isCompact_range f.continuous).isClosed
  refine ⟨(injective_iff_map_eq_zero _).2 fun r hr => ?_, fun c => ?_⟩
  · let E : Set (I × Y) := {z | z.1 = 1 ∧ z.2 ∈ range f}
    obtain ⟨w, hw⟩ := T.triple (incl f) (tip f) E {z | z.1 = 0 ∨ z.2 ∈ range f} (fun _ h => .inr h.2) Subtype.val_injective
      ((closed_level 1).inter (hc.preimage continuous_snd)) (fun z => ⟨And.left, fun h => ⟨h, mapsTo_proj f h⟩⟩) (fun z => z.2)
      (fun z h _ => ⟨⟨z, h⟩, rfl⟩) (T.map .snd E _ (fun _ h => h.2) r) ((T.map_map r).trans hr)
    obtain rfl := T.null w ⟨fun z => (min z.1 z.2.1, z.2.2), by fun_prop⟩ 1 0 (fun t z => Or.imp_left fun h => by simp [h])
      (by simp [le_one']) (by simp)
    have := congrArg (T.map ⟨fun y => (1, y), by fun_prop⟩ (range f) E fun _ h => ⟨rfl, h⟩) hw
    rw [map_zero, map_zero] at this
    exact ((this.trans (T.map_map r)).trans (T.map_id r)).symm
  · obtain ⟨w, rfl⟩ := T.triple (side f) {z | z.1 = 1} (tip f) {z | z.1.2 ∈ range f} (mapsTo_proj f) (side_inj f hf) (isClosed_tip f)
      (fun _ => Iff.rfl) (fun z => ⟨_, rfl⟩) (by rintro ⟨⟨t, y⟩, h⟩ ⟨x, rfl : f x = y⟩ _; exact ⟨(t, x), rfl⟩) c (T.null_cone _)
    obtain ⟨r, rfl⟩ := (T.excision (f := proj f) (A := {z | z.1.2 ∈ range f}) (B := range f) (hf := fun _ h => h)
      ⟨hc, fun _ h => h, fun x y h (e : x.1.2 = y.1.2) =>
        Subtype.ext (Prod.ext ((x.2.resolve_right h).trans (y.2.resolve_right (e ▸ h)).symm) e), fun y _ => ⟨base f y, rfl⟩⟩).2 w
    exact ⟨r, Eq.symm (T.map_map r)⟩

def d : T.loop.Abs X →+ T.H (range f) := (AddEquiv.ofBijective _ (T.γ_bij hf)).symm.toAddMonoidHom.comp
  ((T.β f).comp (AddEquiv.ofBijective _ (T.α_bij hf)).symm.toAddMonoidHom)

theorem γ_d (c) : T.γ f (T.d hf (T.α f c)) = T.β f c :=
  ((AddEquiv.ofBijective _ (T.γ_bij hf)).apply_symm_apply _).trans
    (congrArg (T.β f) ((AddEquiv.ofBijective _ (T.α_bij hf)).symm_apply_apply c))

theorem d_natural {f' : C(X', Y')} (hf' : Injective f') (a : C(X, X')) (b : C(Y, Y')) (h : ∀ x, b (f x) = f' (a x))
    (hb : MapsTo b (range f) (range f')) (x : T.loop.Abs X') : T.d hf (T.loop.out a x) = T.map b _ _ hb (T.d hf' x) := by
  obtain ⟨c, rfl⟩ := (T.α_bij hf').2 x
  let m : C(Cone f, Cone f') := ⟨fun z => ⟨(z.1.1, b z.1.2), z.2.imp_right fun k => hb k⟩, by fun_prop⟩
  have h1 : T.loop.out a (T.α f' c) = T.α f (T.map m (ends f) (ends f') (fun _ k => k) c) :=
    T.square fun z => Subtype.ext (Prod.ext rfl (h _).symm)
  have h2 (r) : T.γ f (T.map b _ _ hb r) = T.map m (tip f) (tip f') (fun _ k => k) (T.γ f' r) := T.square fun _ => rfl
  apply (T.γ_bij hf).1
  rw [h1, h2, γ_d, γ_d]
  exact T.square fun _ => rfl

theorem exact_rel (r : T.H (range f)) : T.out (.id Y) r = 0 ↔ ∃ x, T.d hf x = r := by
  rw [← show T.out (base f) (T.γ f r) = T.out (.id Y) r from T.map_map r]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := T.triple (base f) ∅ (tip f) (ends f) (fun _ h => .inr h) (fun _ _ e => congrArg (·.1.2) e) (isClosed_tip f)
      (by simp [tip, base]) (fun _ => .inl rfl) (fun z h k => ⟨z.1.2, Subtype.ext (Prod.ext (Or.resolve_right h k).symm rfl)⟩) _ h
    exact ⟨T.α f c, (T.γ_bij hf).1 ((T.γ_d hf c).trans hc)⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨c, rfl⟩ := (T.α_bij hf).2 x
    rw [γ_d]
    exact (T.map_map c).trans (T.zero fun _ => .inl rfl)

theorem exact_loop (x : T.loop.Abs X) : T.d hf x = 0 ↔ ∃ y : T.loop.Abs Y, T.loop.out f y = x := by
  have key (y : T.loop.Abs Y) : T.α f (T.map (incl f) (ends f) (bd ∅) (fun _ h => .inl h) y) = T.loop.out f y := T.map_map y
  rw [← map_eq_zero_iff _ (T.γ_bij hf).1]
  constructor
  · obtain ⟨c, rfl⟩ := (T.α_bij hf).2 x
    rw [γ_d]
    intro h
    obtain ⟨w, -, rfl⟩ := T.extend (incl f) (tip f) (ends f) {z | z.1 = 1} (bd ∅) (fun _ h => .inr h) (fun _ h => .inl (.inr h)) (fun _ h => h)
      (fun _ h => .inl h) Subtype.val_injective (closed_level 1) (fun _ h => h)
      (fun z h k => have := (Or.resolve_right h id).resolve_right k; ⟨⟨z, .inl this⟩, .inl this, rfl⟩) 0 c ((map_zero _).trans h.symm)
    exact ⟨w, (key w).symm⟩
  · rintro ⟨y, rfl⟩
    rw [← key, γ_d]
    refine (T.square (f := .id _) (g := incl f) (A := tip f) (C := bd ∅) (f' := incl f) (g' := .id _) (B' := {z | z.1 = 1}) (hf' := fun _ h => h) (hg' := fun _ h => .inl (.inr h))
      fun _ => rfl).trans ?_
    exact (congrArg _ (T.null_cone _)).trans (map_zero _)

end PairTheory

structure Link (T T' : PairTheory) where
  δ : ∀ {A B C D : CompHaus.{0}} {f : C(A, B)} {g : C(A, C)} {u : C(B, D)} {v : C(C, D)}, IsGlue f g u v → T.Abs A →+ T'.Abs D
  natural : ∀ {A B C D A' B' C' D' : CompHaus.{0}} {f : C(A, B)} {g : C(A, C)} {u : C(B, D)} {v : C(C, D)} (s : IsGlue f g u v)
    {f' : C(A', B')} {g' : C(A', C')} {u' : C(B', D')} {v' : C(C', D')} (s' : IsGlue f' g' u' v')
    (a : C(A, A')) (b : C(B, B')) (c : C(C, C')) (d : C(D, D')), b.comp f = f'.comp a → d.comp u = u'.comp b → d.comp v = v'.comp c →
    ∀ x, δ s (T.out a x) = T'.out d (δ s' x)
  exact₁ : ∀ {A B C D : CompHaus.{0}} {f : C(A, B)} {g : C(A, C)} {u : C(B, D)} {v : C(C, D)} (s : IsGlue f g u v) (w : T'.Abs D),
    T'.out u w = 0 ∧ T'.out v w = 0 ↔ ∃ x, δ s x = w
  exact₂ : ∀ {A B C D : CompHaus.{0}} {f : C(A, B)} {g : C(A, C)} {u : C(B, D)} {v : C(C, D)}, IsGlue f g u v →
    ∀ (y : T.Abs B) (z : T.Abs C), T.out f y = T.out g z → ∃ w : T.Abs D, T.out u w = y ∧ T.out v w = z
  exact₃ : ∀ {A B C D : CompHaus.{0}} {f : C(A, B)} {g : C(A, C)} {u : C(B, D)} {v : C(C, D)} (s : IsGlue f g u v) x,
    δ s x = 0 ↔ ∃ (y : T.Abs B) (z : T.Abs C), T.out f y + T.out g z = x

theorem mapsTo_of_comm {f : C(X, Y)} {f' : C(X', Y')} {a : C(X, X')} {b : C(Y, Y')} (h : ∀ x, b (f x) = f' (a x)) :
    MapsTo b (range f) (range f') := by rintro _ ⟨x, rfl⟩; exact ⟨_, (h x).symm⟩

namespace PairTheory
variable (T : PairTheory) {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
  [CompactSpace A] [CompactSpace B] [CompactSpace C] [CompactSpace D] [T2Space A] [T2Space B] [T2Space C] [T2Space D]
  {f : C(A, B)} {g : C(A, C)} {u : C(B, D)} {v : C(C, D)} (s : IsGlue f g u v)

def exc : T.H (range v) ≃+ T.H (range f) := .ofBijective (T.map u _ _ (mapsTo_of_comm s.comm)) <| T.excision
  ⟨(isCompact_range v.continuous).isClosed, fun b ⟨c, h⟩ => s.mem b c h.symm,
    fun x y h e => s.injOn h (by rintro ⟨a, rfl⟩; exact h (s.mem _ _ (e.trans (s.comm a)))) e, fun d h => (s.cover d).resolve_right h⟩

theorem out_out_eq_out_exc (r) : T.out u (T.out (.id D) r) = T.out (.id B) (T.exc s r) := T.square (hg' := mapsTo_of_comm s.comm) fun _ => rfl

theorem out_rel (r : T.H (range v)) : T.out v (T.out (.id D) r) = 0 := (T.map_map r).trans (T.zero fun _ => ⟨_, rfl⟩)

theorem exc_d_eq_d_loop_out (z) : T.exc s (T.d s.inj_v z) = T.d s.inj_f (T.loop.out g z) :=
  (T.d_natural s.inj_f s.inj_v g u s.comm (mapsTo_of_comm s.comm) z).symm

def δ : T.loop.Abs A →+ T.Abs D := (T.out (.id D)).comp ((T.exc s).symm.toAddMonoidHom.comp (T.d s.inj_f))

theorem δ_apply (x) : T.δ s x = T.out (.id D) ((T.exc s).symm (T.d s.inj_f x)) := rfl

def link : Link T.loop T where
  δ s := T.δ s
  natural s _ _ _ _ s' a b c d h1 h2 h3 x := by
    have hb := mapsTo_of_comm (DFunLike.congr_fun h1)
    have hd := mapsTo_of_comm (DFunLike.congr_fun h3)
    obtain ⟨r, hr⟩ := (T.exc s').surjective (T.d s'.inj_f x)
    have : T.exc s (T.map d _ _ hd r) = T.map b _ _ hb (T.exc s' r) :=
      T.square (hf := mapsTo_of_comm s.comm) (hg' := mapsTo_of_comm s'.comm) (DFunLike.congr_fun h2)
    rw [δ_apply, δ_apply, T.d_natural s.inj_f s'.inj_f a b (DFunLike.congr_fun h1) hb, ← hr, ← this, AddEquiv.symm_apply_apply,
      AddEquiv.symm_apply_apply]
    exact T.square fun _ => rfl
  exact₁ s w := by
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨r, rfl⟩ := T.exists_rel _ s.inj_v w h2
      obtain ⟨x, hx⟩ := (T.exact_rel s.inj_f _).1 ((T.out_out_eq_out_exc s r).symm.trans h1)
      exact ⟨x, by rw [δ_apply, hx, AddEquiv.symm_apply_apply]⟩
    · rintro ⟨x, rfl⟩
      rw [δ_apply, out_rel, T.out_out_eq_out_exc s, AddEquiv.apply_symm_apply, T.exact_rel s.inj_f]
      exact ⟨⟨x, rfl⟩, rfl⟩
  exact₂ {A B C D f g u v} s y z h := by
    obtain ⟨w, rfl⟩ := (T.exact_loop s.inj_v z).1 ((T.exc s).injective (by rw [exc_d_eq_d_loop_out, map_zero, exact_loop]; exact ⟨y, h⟩))
    obtain ⟨r, hr⟩ := T.loop.exists_rel f s.inj_f (y - T.loop.out u w) (by
      rw [map_sub, h, sub_eq_zero]; exact (T.loop.square s.comm).symm)
    obtain ⟨r, rfl⟩ := (T.loop.exc s).surjective r
    exact ⟨w + T.loop.out (.id D) r, by rw [map_add, T.loop.out_out_eq_out_exc s, hr]; abel, by rw [map_add, out_rel, add_zero]⟩
  exact₃ {A B C D f g u v} s x := by
    rw [δ_apply, T.exact_rel s.inj_v, exists_comm]
    refine exists_congr fun z => ?_
    rw [AddEquiv.eq_symm_apply, exc_d_eq_d_loop_out, eq_comm, ← sub_eq_zero, ← map_sub, exact_loop]
    simp only [eq_sub_iff_add_eq]

theorem exact₁ (w : T.Abs D) : T.out u w = 0 ∧ T.out v w = 0 ↔ ∃ x, T.δ s x = w :=
  T.link.exact₁ (A := .of A) (B := .of B) (C := .of C) (D := .of D) s w

theorem exact₃ (x) : T.δ s x = 0 ↔ ∃ (y : T.loop.Abs B) (z : T.loop.Abs C), T.loop.out f y + T.loop.out g z = x :=
  T.link.exact₃ (A := .of A) (B := .of B) (C := .of C) (D := .of D) s x

end PairTheory

def Link.transport {T T' S : PairTheory} (L : Link T T') (e : ∀ X : CompHaus.{0}, S.Abs X ≃+ T.Abs X)
    (he : ∀ (X Y : CompHaus.{0}) (f : C(X, Y)) y, e X (S.out f y) = T.out f (e Y y)) : Link S T' where
  δ s := (L.δ s).comp (e _).toAddMonoidHom
  natural s _ _ _ _ s' a b c d h1 h2 h3 x := (congrArg (L.δ s) (he _ _ a x)).trans (L.natural s s' a b c d h1 h2 h3 _)
  exact₁ s w := (L.exact₁ s w).trans (e _).surjective.exists
  exact₂ s y z h := by
    obtain ⟨w, h1, h2⟩ := L.exact₂ s (e _ y) (e _ z) (by rw [← he, ← he, h])
    obtain ⟨w, rfl⟩ := (e _).surjective w
    exact ⟨w, (e _).injective ((he ..).trans h1), (e _).injective ((he ..).trans h2)⟩
  exact₃ {A B C D f g u v} s x := by
    refine (L.exact₃ s (e _ x)).trans ?_
    simp only [(e B).surjective.exists, (e C).surjective.exists, ← he, ← map_add, (e A).injective.eq_iff]

end ArtinAllFields.ComplexKTheory.KTheoryExactness

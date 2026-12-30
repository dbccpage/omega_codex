import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.FiniteCarriers

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Filter FinAb

abbrev FinAb.quot {I : Index} (A : FinAb I) (H : ∀ i, AddSubgroup (A i)) : FinAb I :=
  ⟨⟨fun i => A i ⧸ H i, A.tame.of_le <| .of_forall fun i => by
    have := I.U_pos i
    rw [abs_of_nonneg (by positivity)]
    gcongr
    exacts [mod_cast Nat.card_pos, Nat.card_le_card_of_surjective _ QuotientAddGroup.mk_surjective]⟩⟩

structure Nullity (I : Index) (κ : Type) where
  Obj : FinAb I → Type 1
  Mor {A B : FinAb I} : A.Hom B → Obj A → Obj B → Prop
  prod {A B : FinAb I} : Obj A → Obj B → Obj (A.prod B)
  null {A : FinAb I} : κ → Obj A → (∀ i, AddSubgroup (A i)) → I.K
  mor_id {A} (Y : Obj A) : Mor (.id A) Y Y
  mor_zero {A B} (Y : Obj A) (Z : Obj B) : Mor 0 Y Z
  mor_sub {A B : FinAb I} {f g : A.Hom B} {Y Z} : Mor f Y Z → Mor g Y Z → Mor (f - g) Y Z
  mor_comp {A B C : FinAb I} {f : A.Hom B} {g : B.Hom C} {X Y Z} : Mor g Y Z → Mor f X Y → Mor (g.comp f) X Z
  mor_prod {A B C : FinAb I} {f : A.Hom B} {g : A.Hom C} {X Y Z} : Mor (f.prod g) X (prod Y Z) ↔ Mor f X Y ∧ Mor g X Z
  null_bot {A} (k) (Y : Obj A) : null k Y (fun _ => ⊥) = 0
  null_mono {A} (k) (Y : Obj A) {H K} : (∀ᶠ i in I.𝒰, H i ≤ K i) → null k Y H ≤ null k Y K
  null_prod {A B} (k) (Y : Obj A) (Z : Obj B) (H K) : null k (prod Y Z) (fun i => (H i).prod (K i)) = null k Y H + null k Z K
  null_split {A B : FinAb I} {f : A.Hom B} {Y Z} (k H K) : Mor f Y Z →
    null k Y H + null k Z K ≤ null k Y (fun i => H i ⊓ (K i).comap (f i)) + null k Z fun i => (H i).map (f i) ⊔ K i

namespace Nullity
variable {I : Index} {κ : Type} (S : Nullity I κ) {A B : FinAb I}

structure Probe where
  {A : FinAb I}
  Y : S.Obj A
  H : ∀ i, AddSubgroup (A i)

namespace Probe
variable {S} (P Q : S.Probe) {R : S.Probe}

def rk (k : κ) (f : P.A.Hom B) : I.K := S.null k P.Y P.H - S.null k P.Y fun i => P.H i ⊓ (f i).ker

abbrev ker (f : P.A.Hom B) : S.Probe := ⟨P.Y, fun i => P.H i ⊓ (f i).ker⟩
abbrev prod : S.Probe := ⟨S.prod P.Y Q.Y, fun i => (P.H i).prod (Q.H i)⟩

structure Maps (u : P.A.Hom Q.A) : Prop where
  mor : S.Mor u P.Y Q.Y
  mem : ∀ᶠ i in I.𝒰, ∀ z ∈ P.H i, u i z ∈ Q.H i

structure Covers (u : P.A.Hom Q.A) : Prop extends P.Maps Q u where
  le {B : FinAb I} (k) (f : Q.A.Hom B) : Q.rk k f ≤ P.rk k (f.comp u)

def Lifts (a : P.A.Hom A) (f : Q.A.Hom A) : Prop := ∃ u, P.Maps Q u ∧ ∀ᶠ i in I.𝒰, ∀ z ∈ P.H i, f i (u i z) = a i z

variable {P Q}

theorem maps_id : P.Maps P (.id _) := ⟨S.mor_id _, .of_forall fun _ _ => id⟩
theorem maps_zero : P.Maps Q 0 := ⟨S.mor_zero _ _, .of_forall fun _ _ _ => zero_mem _⟩

theorem Maps.sub {u v} (h : P.Maps Q u) (k : P.Maps Q v) : P.Maps Q (u - v) :=
  ⟨S.mor_sub h.1 k.1, (h.2.and k.2).mono fun _ h z m => sub_mem (h.1 z m) (h.2 z m)⟩

theorem Maps.comp {u v} (k : Q.Maps R v) (h : P.Maps Q u) : P.Maps R (v.comp u) :=
  ⟨S.mor_comp k.1 h.1, (h.2.and k.2).mono fun _ h z m => h.2 _ (h.1 z m)⟩

theorem Maps.prod {u v} (h : P.Maps Q u) (k : P.Maps R v) : P.Maps (Q.prod R) (u.prod v) :=
  ⟨S.mor_prod.2 ⟨h.1, k.1⟩, (h.2.and k.2).mono fun _ h z m => ⟨h.1 z m, h.2 z m⟩⟩

theorem maps_fst : (P.prod Q).Maps P (.fst _ _) :=
  ⟨((S.mor_prod (f := .fst _ _) (g := .snd _ _)).1 (S.mor_id _)).1, .of_forall fun _ _ => And.left⟩

theorem maps_snd : (P.prod Q).Maps Q (.snd _ _) :=
  ⟨((S.mor_prod (f := .fst _ _) (g := .snd _ _)).1 (S.mor_id _)).2, .of_forall fun _ _ => And.right⟩

theorem maps_ker {f : P.A.Hom B} : (P.ker f).Maps P (.id _) := ⟨S.mor_id _, .of_forall fun _ _ => And.left⟩

theorem Lifts.comp {a : Q.A.Hom A} {f u} (h : Q.Lifts R a f) (k : P.Maps Q u) : P.Lifts R (a.comp u) f :=
  let ⟨_, m, e⟩ := h; ⟨_, m.comp k, (k.2.and e).mono fun _ h z m => h.2 _ (h.1 z m)⟩

theorem rk_mono {f : P.A.Hom A} {g : P.A.Hom B} (k) (h : ∀ᶠ i in I.𝒰, ∀ z ∈ P.H i, f i z = 0 → g i z = 0) :
    P.rk k g ≤ P.rk k f := sub_le_sub_left (S.null_mono k _ (h.mono fun _ h z m => by exact ⟨m.1, h z m.1 m.2⟩)) _

theorem Maps.rk_le {u} (h : P.Maps Q u) (k) (f : Q.A.Hom B) : P.rk k (f.comp u) ≤ Q.rk k f := by
  have := (S.null_split k P.H (Q.ker f).H h.1).trans <| add_le_add
    (S.null_mono k _ (K := (P.ker (f.comp u)).H) (.of_forall fun _ _ m => ⟨m.1, m.2.2⟩))
    (S.null_mono k _ (K := Q.H) (h.2.mono fun _ h => sup_le (AddSubgroup.map_le_iff_le_comap.2 h) inf_le_left))
  exact sub_le_sub_iff.2 (this.trans_eq (add_comm _ _))

theorem triangle {C : FinAb I} (k) (h : P.A.Hom C) (a : P.A.Hom A) (f : Q.A.Hom A) :
    P.rk k h + Q.rk k f ≤ ((P.prod Q).ker (a.coprod f)).rk k (h.comp (.fst _ _)) + (P.prod Q).rk k (a.coprod f) := by
  have := (S.null_split k (((P.prod Q).ker (a.coprod f)).ker (h.comp (.fst _ _))).H (fun _ => ⊥) maps_fst.1).trans <| add_le_add
    (S.null_mono k _ (K := fun i => (⊥ : AddSubgroup (P.A i)).prod ((Q.ker f).H i)) (.of_forall fun i z m => by
      refine ⟨m.2, m.1.1.1.2, ?_⟩
      have e : a i z.1 + f i z.2 = 0 := m.1.1.2
      rwa [show z.1 = 0 from m.2, map_zero, zero_add] at e))
    (S.null_mono k _ (K := (P.ker h).H) (.of_forall fun i =>
      sup_le (AddSubgroup.map_le_iff_le_comap.2 fun z m => ⟨m.1.1.1, m.2⟩) bot_le))
  rw [S.null_prod, S.null_bot] at this
  have e := S.null_prod k P.Y Q.Y P.H Q.H
  unfold rk
  linarith

theorem Covers.comp {u v} (k : Q.Covers R v) (h : P.Covers Q u) : P.Covers R (v.comp u) :=
  ⟨k.1.comp h.1, fun c f => (k.2 c f).trans (h.2 c _)⟩

theorem covers_fst : (P.prod Q).Covers P (.fst _ _) := ⟨maps_fst, fun k f => (maps_id.prod maps_zero).rk_le k (f.comp (.fst _ _))⟩
theorem covers_snd : (P.prod Q).Covers Q (.snd _ _) := ⟨maps_snd, fun k f => (maps_zero.prod maps_id).rk_le k (f.comp (.snd _ _))⟩

theorem exists_lifts {a : P.A.Hom A} {f} (h : ∀ k, (P.prod Q).rk k (a.coprod f) ≤ Q.rk k f) :
    ∃ (R : S.Probe) (u : R.A.Hom P.A), R.Covers P u ∧ R.Lifts Q (a.comp u) f :=
  ⟨(P.prod Q).ker (a.coprod f), .fst _ _, ⟨maps_fst.comp maps_ker, fun k g => by linarith [triangle k g a f, h k]⟩,
    _, maps_zero.sub (maps_snd.comp maps_ker), .of_forall fun i z m => by
      simpa [neg_eq_iff_add_eq_zero, add_comm] using show a i z.1 + f i z.2 = 0 from m.2⟩

end Probe

inductive Chain : S.Probe → Type 1
  | root (P) : Chain P
  | step {P Q : S.Probe} (c : Chain Q) (u) : P.Covers Q u → Chain P

abbrev Position := Σ P, S.Chain P

variable {S} in
abbrev Position.step (p : S.Position) {P : S.Probe} {u} (h : P.Covers p.1 u) : S.Position := ⟨P, p.2.step u h⟩

structure IsCone (O : Set S.Position) : Prop where
  nonempty : O.Nonempty
  step {p P u} (h : Probe.Covers P p.1 u) : p ∈ O → Position.step p h ∈ O

def dense : Filter S.Position where
  sets := {T | ∀ O, S.IsCone O → ∃ O', S.IsCone O' ∧ O' ⊆ O ∧ O' ⊆ T}
  univ_sets O h := ⟨O, h, le_rfl, le_top⟩
  sets_of_superset h le O k := let ⟨O', a, b, c⟩ := h O k; ⟨O', a, b, c.trans le⟩
  inter_sets h h' O k := let ⟨O', a, b, c⟩ := h O k; let ⟨O'', d, e, f⟩ := h' O' a
    ⟨O'', d, e.trans b, Set.subset_inter (e.trans c) f⟩

theorem eventually_iff {T : S.Position → Prop} :
    (∀ᶠ p in S.dense, T p) ↔ ∀ O, S.IsCone O → ∃ O', S.IsCone O' ∧ O' ⊆ O ∧ ∀ ⦃p⦄, p ∈ O' → T p := .rfl

attribute [irreducible] dense

def names (A : FinAb I) : AddSubgroup (∀ p : S.Position, p.1.A.Hom A) where
  carrier := {x | ∀ᶠ p : S.Position in S.dense, ∀ {P : S.Probe} {u} (h : P.Covers p.1 u), x (p.step h) = (x p).comp u}
  zero_mem' := .of_forall fun _ _ _ _ => rfl
  add_mem' h k := (Eventually.and h k).mono fun _ h _ _ c => congrArg₂ (· + ·) (h.1 c) (h.2 c)
  neg_mem' h := Eventually.mono h fun _ h _ _ c => congrArg (-·) (h c)

def zeros (A : FinAb I) : AddSubgroup (S.names A) where
  carrier := {x | ∀ᶠ p : S.Position in S.dense, ∀ᶠ i : I in I.𝒰, ∀ z ∈ p.1.H i, x.1 p i z = 0}
  zero_mem' := .of_forall fun _ => .of_forall fun _ _ _ => rfl
  add_mem' h k := (Eventually.and h k).mono fun _ h => (h.1.and h.2).mono fun _ h z m => by simp [h.1 z m, h.2 z m]
  neg_mem' h := Eventually.mono h fun _ h => h.mono fun _ h z m => by simp [h z m]

section
variable {S}

theorem exists_position (P : S.Probe) {T : S.Position → Prop} (h : ∀ᶠ p in S.dense, T p) : ∃ p, T p :=
  let ⟨_, c, _, le⟩ := S.eventually_iff.1 h .univ ⟨⟨⟨P, .root P⟩, trivial⟩, fun _ => id⟩; c.1.mono le

theorem eventually_dense {T : S.Position → Prop} (h : ∀ᶠ p in S.dense,
    (∀ {P : S.Probe} {u} (c : P.Covers p.1 u), T p → T (p.step c)) ∧ ∃ (P : S.Probe) (u : _) (c : P.Covers p.1 u), T (p.step c)) :
    ∀ᶠ p in S.dense, T p := S.eventually_iff.2 fun O k =>
  let ⟨O', ⟨⟨_, m⟩, step⟩, le, h⟩ := S.eventually_iff.1 h O k; let ⟨_, _, c, t⟩ := (h m).2
  ⟨{p ∈ O' | T p}, ⟨⟨_, step c m, t⟩, fun c m => ⟨step c m.1, (h m.1).1 c m.2⟩⟩, fun _ m => le m.1, fun _ => And.right⟩

open Classical in
def Chain.witness (R : ∀ p : S.Position, p.1.A.Hom A → Prop) : ∀ {P : S.Probe}, S.Chain P → P.A.Hom A
  | _, .root _ => 0
  | _, .step c u h => if R ⟨_, c⟩ (c.witness R) then (c.witness R).comp u else epsilon (R ⟨_, c.step u h⟩)

theorem exists_name {R : ∀ p : S.Position, p.1.A.Hom A → Prop} (h : ∀ᶠ p in S.dense,
    (∀ {P : S.Probe} {u} (c : P.Covers p.1 u) f, R p f → R (p.step c) (f.comp u)) ∧
      ∃ (P : S.Probe) (u : _) (c : P.Covers p.1 u) (f : _), R (p.step c) f) : ∃ x : S.names A, ∀ᶠ p in S.dense, R p (x.1 p) := by
  have e (p : S.Position) (r : R p (p.2.witness R)) {P : S.Probe} {u} (c : P.Covers p.1 u) :
    (p.step c).2.witness R = (p.2.witness R).comp u := ite_eq_left r
  have k : ∀ᶠ p in S.dense, R p (p.2.witness R) := eventually_dense <| h.mono fun p ⟨a, P, u, c, f⟩ => by
    refine ⟨fun c r => e p r c ▸ a c _ r, P, u, c, ?_⟩
    by_cases r : R p (p.2.witness R)
    · exact e p r c ▸ a c _ r
    · rw [show (p.step c).2.witness R = _ from ite_eq_right r]
      exact Classical.epsilon_spec f
  exact ⟨⟨fun p => p.2.witness R, k.mono e⟩, k⟩

theorem mk_eq_mk {x y : S.names A} : (x : S.names A ⧸ S.zeros A) = y ↔
    ∀ᶠ p in S.dense, ∀ᶠ i in I.𝒰, ∀ z ∈ p.1.H i, x.1 p i z = y.1 p i z :=
  QuotientAddGroup.eq_iff_sub_mem.trans <| eventually_congr <| .of_forall fun _ => by simp [sub_eq_zero]

def rename (f : A.Hom B) : S.names A →+ S.names B :=
  .mk' (fun x => ⟨fun p => f.comp (x.1 p), Eventually.mono x.2 fun _ h _ _ c => congrArg f.comp (h c)⟩) fun _ _ => by ext; simp

end

def elements : FinElements I where
  E A := S.names A ⧸ S.zeros A
  hom f := QuotientAddGroup.map _ _ (rename f) fun _ h => Eventually.mono h fun _ h => h.mono fun i h z m =>
    (congrArg (f i) (h z m)).trans (map_zero _)
  hom_id := by rintro _ ⟨x⟩; rfl
  hom_comp := by rintro _ _ _ _ _ ⟨x⟩; rfl
  hom_add := by rintro _ _ _ _ ⟨x⟩; rfl
  hom_congr h := AddMonoidHom.ext <| by
    rintro ⟨x⟩
    exact mk_eq_mk.2 (.of_forall fun p => h.mono fun i h z _ => congr($h (x.1 p i z)))

abbrev E (A : FinAb I) := S.elements.E A

namespace Probe
variable {S} {P Q : S.Probe}

def val (x : S.names A) : S.E A := QuotientAddGroup.mk x

theorem val_surjective (x : S.E A) : ∃ y, val y = x := QuotientAddGroup.mk_surjective x

def set (Q : S.Probe) : AddSubgroup (S.E Q.A) := .ofSub (val '' {x | ∀ᶠ p : S.Position in S.dense, p.1.Maps Q (x.1 p)})
  ⟨_, 0, .of_forall fun _ => maps_zero, rfl⟩ <| by
    rintro _ ⟨x, h, rfl⟩ _ ⟨y, k, rfl⟩
    exact ⟨x - y, (Eventually.and h k).mono fun _ h => h.1.sub h.2, sub_eq_add_neg (val x) (val y)⟩

abbrev image (Q : S.Probe) (f : Q.A.Hom A) : AddSubgroup (S.E A) := Q.set.map (S.elements.hom f)

theorem val_mem_image {x : S.names A} {f} (h : ∀ᶠ p in S.dense, ∃ (R : S.Probe) (u : _), R.Covers p.1 u ∧ R.Lifts Q ((x.1 p).comp u) f) :
    val x ∈ Q.image f := by
  obtain ⟨y, k⟩ := exists_name (R := fun p u => p.1.Maps Q u ∧ ∀ᶠ i in I.𝒰, ∀ z ∈ p.1.H i, f i (u i z) = x.1 p i z) <|
    (h.and x.2).mono fun p ⟨⟨R, u, c, l⟩, e⟩ =>
      ⟨fun c _ r => ⟨r.1.comp c.1, e c ▸ (c.mem.and r.2).mono fun _ h z m => h.2 _ (h.1 z m)⟩, R, u, c, e c ▸ l⟩
  exact ⟨val y, ⟨y, k.mono fun _ => And.left, rfl⟩, mk_eq_mk.2 (k.mono fun _ => And.right)⟩

theorem Maps.app_mem {u x} (h : P.Maps Q u) (m : x ∈ P.set) : u.app x ∈ Q.set :=
  let ⟨y, k, e⟩ := m; ⟨rename u y, Eventually.mono k fun _ => h.comp, congrArg u.app e⟩

theorem Lifts.image_le {a : P.A.Hom A} {f} (h : P.Lifts Q a f) : P.image a ≤ Q.image f := by
  rintro _ ⟨_, ⟨z, m, rfl⟩, rfl⟩
  obtain ⟨u, h, e⟩ := h
  exact ⟨_, h.app_mem ⟨z, m, rfl⟩, mk_eq_mk.2 (Eventually.mono m fun _ h => (h.2.and e).mono fun _ h z m => h.2 _ (h.1 z m))⟩

theorem set_ker (f : P.A.Hom B) : (P.ker f).set = P.set ⊓ (S.elements.hom f).ker := by
  ext x
  constructor
  · rintro ⟨y, k, rfl⟩
    exact ⟨⟨y, Eventually.mono k fun _ => maps_ker.comp, rfl⟩,
      (mk_eq_mk (y := 0)).2 (Eventually.mono k fun _ h => h.2.mono fun _ h z m => (h z m).2)⟩
  · rintro ⟨⟨y, k, rfl⟩, e⟩
    exact ⟨y, (Eventually.and k ((mk_eq_mk (y := 0)).1 e)).mono fun _ h =>
      ⟨h.1.1, (h.1.2.and h.2).mono fun _ h z m => ⟨h.1 z m, h.2 z m⟩⟩, rfl⟩

theorem mem_prod {x} : x ∈ (P.prod Q).set ↔ (Hom.fst _ _).app x ∈ P.set ∧ (Hom.snd _ _).app x ∈ Q.set :=
  ⟨fun m => ⟨maps_fst.app_mem m, maps_snd.app_mem m⟩, fun m => FinElements.pair_eta x ▸
    add_mem ((maps_id.prod maps_zero).app_mem m.1) ((maps_zero.prod maps_id).app_mem m.2)⟩

theorem image_coprod (a : P.A.Hom A) (f) : (P.prod Q).image (a.coprod f) = P.image a ⊔ Q.image f := by
  refine le_antisymm ?_ (sup_le ?_ ?_) <;> rintro _ ⟨x, m, rfl⟩
  · rw [Hom.hom_eq, FinElements.coprod_app]
    exact AddSubgroup.add_mem_sup ⟨_, (mem_prod.1 m).1, rfl⟩ ⟨_, (mem_prod.1 m).2, rfl⟩
  · exact ⟨FinElements.pair x 0, mem_prod.2 (by simpa), by simp⟩
  · exact ⟨FinElements.pair 0 x, mem_prod.2 (by simpa), by simp⟩

theorem rk_le_rk {a : P.A.Hom A} {f} (h : P.image a ≤ Q.image f) (k) : P.rk k a ≤ Q.rk k f := by
  obtain ⟨x, c⟩ := exists_name (R := fun p => p.1.Covers P) <| .of_forall fun p =>
    ⟨fun c _ r => r.comp c, _, _, covers_fst, _, covers_snd⟩
  obtain ⟨_, ⟨y, m, rfl⟩, e⟩ := h ⟨val x, ⟨x, c.mono fun _ h => h.1, rfl⟩, rfl⟩
  obtain ⟨p, c, m, e⟩ := exists_position P (c.and (Eventually.and m (mk_eq_mk.1 e)))
  exact (c.le k a).trans ((rk_mono k (e.mono fun i h z m e => (h z m).symm.trans e)).trans (m.rk_le k f))

theorem image_le {a : P.A.Hom A} {f} (h : ∀ k, (P.prod Q).rk k (a.coprod f) ≤ Q.rk k f) : P.image a ≤ Q.image f := by
  rintro _ ⟨_, ⟨x, m, rfl⟩, rfl⟩
  exact val_mem_image (x := rename a x) <| Eventually.mono m fun p m => exists_lifts fun k =>
    le_trans (((m.comp maps_fst).prod maps_snd).rk_le k (a.coprod f)) (h k)

theorem map_image (a : P.A.Hom A) (f : A.Hom B) : (P.image a).map (S.elements.hom f) = P.image (f.comp a) := by ext; simp
theorem image_id : P.image (.id _) = P.set := by ext; simp

theorem image_ker (a : P.A.Hom A) (f : A.Hom B) : P.image a ⊓ (S.elements.hom f).ker = (P.ker (f.comp a)).image a := by
  ext x
  simp only [image, set_ker, AddSubgroup.mem_inf, AddSubgroup.mem_map, AddMonoidHom.mem_ker, Hom.hom_eq, Hom.comp_app]
  grind

end Probe

open Probe

def sub (Y : S.Obj A) : AddSubgroup (S.E A) := Probe.set ⟨Y, fun _ => ⊤⟩

def Def (X : AddSubgroup (S.E A)) : Prop := ∃ (B C : FinAb I) (Y : S.Obj B) (g : B.Hom C) (f : B.Hom A),
  X = (S.sub Y ⊓ (S.elements.hom g).ker).map (S.elements.hom f)

def dim (k : κ) (X : AddSubgroup (S.E A)) : I.K := Classical.epsilon fun d => ∃ (P : S.Probe) (f : _), X = P.image f ∧ d = P.rk k f

variable {S} {X X' : AddSubgroup (S.E A)} {V : AddSubgroup (S.E B)} {Y : S.Obj A} {Z : S.Obj B}

theorem def_iff : S.Def X ↔ ∃ (P : S.Probe) (f : _), X = P.image f := by
  constructor
  · rintro ⟨B, C, Y, g, f, rfl⟩
    exact ⟨.ker ⟨Y, fun _ => ⊤⟩ g, f, by rw [image, set_ker, sub]⟩
  · rintro ⟨P, f, rfl⟩
    refine ⟨_, P.A.quot P.H, P.Y, fun _ => QuotientAddGroup.mk' _, f, ?_⟩
    rw [sub, ← set_ker (P := ⟨P.Y, _⟩)]
    have : P.H = fun i => ⊤ ⊓ (QuotientAddGroup.mk' (P.H i)).ker := by simp
    exact congrArg (fun H => image ⟨P.Y, H⟩ f) this

theorem Probe.dim_image (k) (P : S.Probe) (f : P.A.Hom A) : S.dim k (P.image f) = P.rk k f :=
  let ⟨_, _, e, d⟩ := Classical.epsilon_spec (p := fun d => ∃ (Q : S.Probe) (g : _), P.image f = Q.image g ∧ d = Q.rk k g)
    ⟨_, P, f, rfl, rfl⟩
  d.trans ((rk_le_rk e.ge k).antisymm (rk_le_rk e.le k))

theorem Probe.dim_set (k) (P : S.Probe) : S.dim k P.set = S.null k P.Y P.H := by
  rw [← image_id, dim_image, rk]; simp [S.null_bot]

theorem app_mem_sub {f : A.Hom B} {x} (h : S.Mor f Y Z) (k : x ∈ S.sub Y) : f.app x ∈ S.sub Z :=
  Maps.app_mem (P := ⟨Y, _⟩) (Q := ⟨Z, _⟩) ⟨h, by simp⟩ k

theorem mem_sub_prod {x} : x ∈ S.sub (S.prod Y Z) ↔ (Hom.fst A B).app x ∈ S.sub Y ∧ (Hom.snd A B).app x ∈ S.sub Z :=
  Iff.trans (by rw [sub, ← funext fun i => AddSubgroup.top_prod_top (G := A i) (N := B i)])
    (mem_prod (P := ⟨Y, fun _ => ⊤⟩) (Q := ⟨Z, fun _ => ⊤⟩))

theorem def_sub (Y : S.Obj A) : S.Def (S.sub Y) := def_iff.2 ⟨⟨Y, _⟩, _, (image_id (P := ⟨Y, _⟩)).symm⟩

theorem Def.map (h : S.Def X) (f : A.Hom B) : S.Def (X.map (S.elements.hom f)) :=
  let ⟨_, a, e⟩ := def_iff.1 h; def_iff.2 ⟨_, _, e ▸ map_image a f⟩

theorem Def.ker (h : S.Def X) (f : A.Hom B) : S.Def (X ⊓ (S.elements.hom f).ker) :=
  let ⟨_, a, e⟩ := def_iff.1 h; def_iff.2 ⟨_, _, e ▸ image_ker a f⟩

theorem Def.sup (h : S.Def X) (k : S.Def X') : S.Def (X ⊔ X') :=
  let ⟨_, a, e⟩ := def_iff.1 h; let ⟨_, f, e'⟩ := def_iff.1 k; def_iff.2 ⟨_, _, e ▸ e' ▸ (image_coprod a f).symm⟩

theorem Probe.image_pull {P Q : S.Probe} (a : P.A.Hom A) (f : A.Hom B) (b : Q.A.Hom B) :
    P.image a ⊓ (Q.image b).comap (S.elements.hom f) = ((P.prod Q).ker ((f.comp a).coprod b)).image (a.comp (.fst _ _)) := by
  ext x
  rw [image.eq_1 (.ker _ _), set_ker]
  constructor
  · rintro ⟨⟨y, m, rfl⟩, z, m', e⟩
    exact ⟨FinElements.pair y (-z), ⟨mem_prod.2 (by simpa using ⟨m, m'⟩), by simpa [add_neg_eq_zero] using e.symm⟩, by simp⟩
  · rintro ⟨y, ⟨m, e⟩, rfl⟩
    exact ⟨⟨_, (mem_prod.1 m).1, by simp⟩, _, neg_mem (mem_prod.1 m).2, by simpa [neg_eq_iff_add_eq_zero, add_comm] using e⟩

theorem Def.pull (h : S.Def X) (f : A.Hom B) (k : S.Def V) : S.Def (X ⊓ V.comap (S.elements.hom f)) :=
  let ⟨_, a, e⟩ := def_iff.1 h; let ⟨_, b, e'⟩ := def_iff.1 k; def_iff.2 ⟨_, _, e ▸ e' ▸ image_pull a f b⟩

theorem Def.inf (h : S.Def X) (k : S.Def X') : S.Def (X ⊓ X') := by convert h.pull (.id A) k; ext; simp

theorem dim_ker (k) (Y : S.Obj A) (f : A.Hom B) :
    S.dim k (S.sub Y ⊓ (S.elements.hom f).ker) = S.null k Y fun i => (f i).ker := by
  rw [sub, ← set_ker (P := ⟨Y, _⟩), dim_set k (.ker ⟨Y, _⟩ f)]; simp

theorem dim_sub (k) (Y : S.Obj A) : S.dim k (S.sub Y) = S.null k Y fun _ => ⊤ := dim_set k ⟨Y, _⟩

theorem Def.dim_mono (h : S.Def X) (h' : S.Def X') (le : X ≤ X') (k) : S.dim k X ≤ S.dim k X' := by
  obtain ⟨⟨P, a, rfl⟩, Q, f, rfl⟩ := And.intro (def_iff.1 h) (def_iff.1 h')
  simpa only [dim_image] using rk_le_rk le k

theorem Def.dim_map (h : S.Def X) (f : A.Hom B) (k) :
    S.dim k (X.map (S.elements.hom f)) + S.dim k (X ⊓ (S.elements.hom f).ker) = S.dim k X := by
  obtain ⟨P, a, rfl⟩ := def_iff.1 h
  rw [map_image, image_ker, dim_image, dim_image, dim_image]
  have : (fun i => P.H i ⊓ (f.comp a i).ker ⊓ (a i).ker) = fun i => P.H i ⊓ (a i).ker := by ext; simp +contextual
  simp only [rk, this, sub_add_sub_cancel]

theorem Def.dim_sup (h : S.Def X) (h' : S.Def X') (k) : S.dim k (X ⊔ X') + S.dim k (X ⊓ X') = S.dim k X + S.dim k X' := by
  have d := (h.map (.inl A A)).sup (h'.map (.inr A A))
  generalize e : X.map (S.elements.hom (.inl A A)) ⊔ X'.map (S.elements.hom (.inr A A)) = D at d
  have m (x y) : FinElements.pair x y ∈ D ↔ x ∈ X ∧ y ∈ X' := by simp [← e, AddSubgroup.mem_sup]
  have ex (T : S.E (A.prod A) → Prop) : (∃ z, T z) ↔ ∃ x y, T (FinElements.pair x y) :=
    ⟨fun ⟨z, t⟩ => ⟨_, _, (FinElements.pair_eta z).symm ▸ t⟩, fun ⟨_, _, t⟩ => ⟨_, t⟩⟩
  have key (f g : (A.prod A).Hom A) (inj : ∀ x y : S.E A, f.app (FinElements.pair x y) = 0 → g.app (FinElements.pair x y) = 0 → x = 0 ∧ y = 0) :
      S.dim k (D.map (S.elements.hom f)) + S.dim k ((D ⊓ (S.elements.hom f).ker).map (S.elements.hom g)) =
        S.dim k D - S.dim k (⊥ : AddSubgroup (S.E (A.prod A))) := by
    have : D ⊓ (S.elements.hom f).ker ⊓ (S.elements.hom g).ker = ⊥ := bot_unique fun z t => by
      obtain ⟨x, y, rfl⟩ := FinElements.exists_pair z
      simpa using inj x y t.1.2 t.2
    linarith [d.dim_map f k, this ▸ (d.ker f).dim_map g k]
  convert (key (.coprod (.id A) (.id A)) (.fst A A) (by simp +contextual [add_eq_zero_iff_eq_neg])).trans
    (key (.fst A A) (.snd A A) (by simp +contextual)).symm using 3 <;> ext x
  · simp [ex, m, AddSubgroup.mem_sup, and_assoc]
  · simp [ex, m, add_eq_zero_iff_neg_eq]
  · simpa [ex, m] using fun _ => ⟨0, zero_mem X'⟩
  · simp [ex, m]

theorem Def.eq_of_dim (h : S.Def X) (h' : S.Def X') (le : X ≤ X') (e : ∀ k, S.dim k X' ≤ S.dim k X) : X = X' := by
  obtain ⟨⟨Q, f, rfl⟩, P, a, rfl⟩ := And.intro (def_iff.1 h) (def_iff.1 h')
  exact le.antisymm <| image_le fun k => by rw [← dim_image, ← dim_image, image_coprod, sup_eq_left.2 le]; exact e k

theorem Def.mem_of_generic (h : S.Def X') {x} (k : ∀ X, S.Def X →
    (∀ {B : FinAb I} (f : A.Hom B) {V}, S.Def V → f.app x ∈ V → X.map (S.elements.hom f) ≤ V) → X ≤ X') : x ∈ X' := by
  obtain ⟨Q, b, rfl⟩ := def_iff.1 h
  obtain ⟨x, rfl⟩ := val_surjective x
  refine val_mem_image (S.eventually_iff.2 fun O c => ?_)
  obtain ⟨O, c, le, e⟩ := S.eventually_iff.1 x.2 O c
  refine ⟨O, c, le, fun p m => exists_lifts <| rk_le_rk <| (image_coprod ..).trans_le <|
    sup_le (k _ (def_iff.2 ⟨_, _, rfl⟩) fun {B} f V d v => ?_) le_rfl⟩
  obtain ⟨R, g, rfl⟩ := def_iff.1 d
  obtain ⟨_, ⟨y, hy, rfl⟩, v⟩ := v
  obtain ⟨O', ⟨⟨q, hq⟩, -⟩, le, t⟩ := S.eventually_iff.1 (Eventually.and hy (mk_eq_mk.1 v))
    {q ∈ O | ∃ u, q.1.Covers p.1 u ∧ x.1 q = (x.1 p).comp u}
    ⟨⟨p, m, _, ⟨maps_id, fun _ _ => le_rfl⟩, rfl⟩, fun d ⟨m, u, a, b⟩ => ⟨c.step d m, _, a.comp d, by rw [e m d, b]; rfl⟩⟩
  obtain ⟨⟨-, u, c, e⟩, hy, v⟩ := And.intro (le hq) (t hq)
  have : q.1.image (f.comp (x.1 q)) = p.1.image (f.comp (x.1 p)) :=
    Def.eq_of_dim (def_iff.2 ⟨_, _, rfl⟩) (def_iff.2 ⟨_, _, rfl⟩)
      (by rintro _ ⟨z, m, rfl⟩; exact ⟨_, c.1.app_mem m, by simp [e]⟩) fun k => by rw [dim_image, dim_image, e]; exact c.le k _
  rw [map_image, ← this]
  exact Lifts.image_le ⟨_, hy, v⟩

theorem app_eq_zero {C : FinAb I} {f : A.Hom B} {g : A.Hom C} {x : S.E A} (h : f.app x = 0)
    (k : ∀ᶠ i in I.𝒰, ∀ a, f i a = 0 → g i a = 0) : g.app x = 0 := by
  obtain ⟨x, rfl⟩ := val_surjective x
  exact (mk_eq_mk (y := 0)).2 (((mk_eq_mk (y := 0)).1 h).mono fun _ h => (h.and k).mono fun _ h z m => h.2 _ (h.1 z m))

attribute [irreducible] elements Probe.set dim

end Nullity
end FiniteCoverTheory.DivisibilityMarkings

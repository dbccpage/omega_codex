import Aleph.«0.0.2.0.1.OccurrenceSupport»
import WitnessedDifference.PointingExtraction

/-! The unnamed structure as one orbit of a free involution. The coverage proof
is in Prop. Turning that proof into a case distinction in Type is a separate step. -/
namespace Unnamed

open Aleph.PointedRelations (PtdRel Hom comp idH hom_ext)
open WitnessedDifference.Beginning (oneOcc oneOcc_initial oneOcc_edge_iff)
open WitnessedDifference.PointingExtraction (UniqueChoice)

structure Ends (X : Type) where
  swap : X → X
  invol : ∀ x, swap (swap x) = x
  free : ∀ x, swap x ≠ x
  oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a

structure Unpointed where
  H : Type
  ends : Ends H

structure PairLabel (X : Type) where
  a : X
  b : X
  distinct : a ≠ b
  covers : ∀ x : X, x = a ∨ x = b

def SamePair {X : Type} (p q : PairLabel X) : Prop :=
  (p.a = q.a ∧ p.b = q.b) ∨ (p.a = q.b ∧ p.b = q.a)

def UnorderedOccurrence (X : Type) := Quot (@SamePair X)

def PairLabel.swapped {X : Type} (p : PairLabel X) : PairLabel X :=
  ⟨p.b, p.a, p.distinct.symm, fun x => (p.covers x).symm⟩

theorem occurrence_forgets_labels {X : Type} (p : PairLabel X) :
    (Quot.mk SamePair p : UnorderedOccurrence X) = Quot.mk SamePair p.swapped :=
  Quot.sound (r := SamePair) (Or.inr ⟨rfl, rfl⟩)

def SinglePair {X : Type} (r : X → X → Prop) : Prop :=
  ∃ a b, a ≠ b ∧ ∀ x y, r x y ↔
    (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def FullSupport {X : Type} (r : X → X → Prop) : Prop :=
  ∀ x, ∃ y, r x y

def Ends.ofLabel {X : Type} [DecidableEq X] (p : PairLabel X) : Ends X := by
  let s (x : X) := if x = p.a then p.b else p.a
  have ha : s p.a = p.b := if_pos rfl
  have hb : s p.b = p.a := if_neg (Ne.symm p.distinct)
  refine ⟨s, ?_, ?_, ⟨p.a, fun x => (p.covers x).imp_right (fun hx => hx.trans ha.symm)⟩⟩
  · intro x
    rcases p.covers x with h | h
    · rw [h, ha, hb]
    · rw [h, hb, ha]
  · intro x
    rcases p.covers x with h | h
    · rw [h, ha]
      exact Ne.symm p.distinct
    · rw [h, hb]
      exact p.distinct

theorem occurrence_iff_ends {X : Type} [DecidableEq X] :
    Nonempty (UnorderedOccurrence X) ↔ Nonempty (Ends X) := by
  constructor
  · rintro ⟨q⟩
    induction q using Quot.ind with
    | _ p => exact ⟨Ends.ofLabel p⟩
  · rintro ⟨p⟩
    obtain ⟨a, ha⟩ := p.oneOrbit
    exact ⟨Quot.mk _ ⟨a, p.swap a, (p.free a).symm, ha⟩⟩

theorem relation_iff_ends {X : Type} [DecidableEq X] (r : X → X → Prop) :
    (SinglePair r ∧ FullSupport r) ↔
      ∃ e : Ends X, ∀ x y, r x y ↔ y = e.swap x := by
  constructor
  · rintro ⟨⟨a, b, hab, pairs⟩, support⟩
    have cover : ∀ x, x = a ∨ x = b := by
      intro x
      obtain ⟨y, hy⟩ := support x
      exact ((pairs x y).mp hy).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    let e := Ends.ofLabel ⟨a, b, hab, cover⟩
    have ha : e.swap a = b := by simp [e, Ends.ofLabel]
    have hb : e.swap b = a := by simp [e, Ends.ofLabel, hab.symm]
    refine ⟨e, fun x y => (pairs x y).trans ?_⟩
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ha.symm
      · exact hb.symm
    · intro h
      rcases cover x with hx | hx
      · rw [hx, ha] at h
        exact Or.inl ⟨hx, h⟩
      · rw [hx, hb] at h
        exact Or.inr ⟨hx, h⟩
  · rintro ⟨e, graph⟩
    obtain ⟨a, ha⟩ := e.oneOrbit
    refine ⟨⟨a, e.swap a, (e.free a).symm, fun x y => (graph x y).trans ?_⟩,
      fun x => ⟨e.swap x, (graph x _).mpr rfl⟩⟩
    constructor
    · intro h
      rcases ha x with hx | hx
      · exact Or.inl ⟨hx, h.trans (congrArg e.swap hx)⟩
      · exact Or.inr ⟨hx, (h.trans (congrArg e.swap hx)).trans (e.invol a)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact (e.invol _).symm

def Unpointed.Orbit (p : Unpointed) :=
  Quot (fun x y : p.H => x = y ∨ y = p.ends.swap x)

theorem unique_occurrence (p : Unpointed) : ∃ o : p.Orbit, ∀ q : p.Orbit, q = o := by
  obtain ⟨a, ha⟩ := p.ends.oneOrbit
  refine ⟨Quot.mk _ a, fun q => Quot.inductionOn q (fun x => ?_)⟩
  rcases ha x with hx | hx
  · exact congrArg (Quot.mk _) hx
  · exact (Quot.sound (r := fun x y : p.H => x = y ∨ y = p.ends.swap x) (Or.inr hx)).symm

def boolModel : Unpointed :=
  ⟨Bool, ⟨Bool.not, by decide, by decide, ⟨false, by decide⟩⟩⟩

def IsIso (p q : Unpointed) : Prop :=
  ∃ (f : p.H → q.H) (g : q.H → p.H),
    (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧
    ∀ x, f (p.ends.swap x) = q.ends.swap (f x)

structure Map (p q : Unpointed) where
  f : p.H → q.H
  commutes : ∀ x, f (p.ends.swap x) = q.ends.swap (f x)

def Map.swapped {p q : Unpointed} (f : Map p q) : Map p q :=
  ⟨fun x => q.ends.swap (f.f x), fun x => congrArg q.ends.swap (f.commutes x)⟩

def MapClass (p q : Unpointed) :=
  Quot (fun f g : Map p q =>
    (∀ x, f.f x = g.f x) ∨ (∀ x, f.swapped.f x = g.f x))

theorem raw_maps_not_unique (p q : Unpointed) :
    ¬ ∃ f : Map p q, ∀ g : Map p q, g = f := by
  rintro ⟨f, unique⟩
  obtain ⟨a, _⟩ := p.ends.oneOrbit
  exact q.ends.free (f.f a) (congrArg (fun g : Map p q => g.f a) (unique f.swapped))

theorem unique_map_class (p q : Unpointed) [DecidableEq p.H] :
    ∃ f : MapClass p q, ∀ g : MapClass p q, g = f := by
  obtain ⟨a, ha⟩ := p.ends.oneOrbit
  obtain ⟨b, hb⟩ := q.ends.oneOrbit
  let f (x : p.H) := if x = a then b else q.ends.swap b
  have f0 : f a = b := if_pos rfl
  have f1 : f (p.ends.swap a) = q.ends.swap b := if_neg (p.ends.free a)
  let m : Map p q := ⟨f, by
    intro x
    rcases ha x with rfl | rfl
    · rw [f1, f0]
    · rw [p.ends.invol, f0, f1, q.ends.invol]⟩
  refine ⟨Quot.mk _ m, fun k => Quot.inductionOn k (fun g => ?_)⟩
  have agrees (u v : Map p q) (h : u.f a = v.f a) : ∀ x, u.f x = v.f x := by
    intro x
    rcases ha x with rfl | rfl
    · exact h
    · rw [u.commutes, v.commutes, h]
  let rel (u v : Map p q) := (∀ x, u.f x = v.f x) ∨ (∀ x, u.swapped.f x = v.f x)
  rcases hb (g.f a) with h | h
  · exact (Quot.sound (r := rel) (Or.inl (agrees m g (f0.trans h.symm)))).symm
  · have hm : m.swapped.f a = q.ends.swap b := congrArg q.ends.swap f0
    exact (Quot.sound (r := rel) (Or.inr (agrees m.swapped g (hm.trans h.symm)))).symm

/-- This selection would commute with every isomorphism. The test uses a self-swap. -/
def InvariantSelection : Prop :=
  ∃ pick : (p : Unpointed) → p.H, ∀ p : Unpointed, p.ends.swap (pick p) = pick p

theorem no_invariant_selection : ¬ InvariantSelection := by
  rintro ⟨pick, h⟩
  exact boolModel.ends.free (pick boolModel) (h boolModel)

/-- A chosen end supplies the pointing. Its partner supplies the other end. -/
def orient (p : Unpointed) (a : p.H) : PtdRel :=
  ⟨p.H, fun x y => x = a ∧ y = p.ends.swap a, a, p.ends.swap a, ⟨rfl, rfl⟩⟩

theorem orient_initial (p : Unpointed) [DecidableEq p.H] (a : p.H) :
    Aleph.PointedRelations.Initial (orient p a) := by
  intro T
  have cover : ∀ x : p.H, x = a ∨ x = p.ends.swap a := by
    obtain ⟨c, hc⟩ := p.ends.oneOrbit
    rcases hc a with e | e
    · subst a
      exact hc
    · rw [e, p.ends.invol]
      exact fun x => (hc x).symm
  let f (x : p.H) := if x = a then T.a else T.b
  have f0 : f a = T.a := if_pos rfl
  have f1 : f (p.ends.swap a) = T.b := if_neg (p.ends.free a)
  refine ⟨⟨f, f0, f1, ?_⟩, ?_⟩
  · intro x y h
    obtain ⟨hx, hy⟩ := h
    show T.r (f x) (f y)
    rw [hx, hy, f0, f1]
    exact T.w
  · intro g
    apply hom_ext
    funext x
    rcases cover x with hx | hx
    · rw [hx]
      exact g.ha.trans f0.symm
    · rw [hx]
      exact g.hb.trans f1.symm

theorem oriented_iso_oneOcc (p : Unpointed) [DecidableEq p.H] (a : p.H) :
    ∃ (f : Hom (orient p a) oneOcc) (g : Hom oneOcc (orient p a)),
      comp g f = idH (orient p a) ∧ comp f g = idH oneOcc := by
  let hi := orient_initial p a
  obtain ⟨f, _⟩ := hi oneOcc
  obtain ⟨g, _⟩ := oneOcc_initial (orient p a)
  exact ⟨f, g, Aleph.PointedRelations.initial_unique hi _ _,
    Aleph.PointedRelations.initial_unique oneOcc_initial _ _⟩

/-- Choosing on fibres presented as predicates with exactly two solutions. -/
def BinarySelection : Prop :=
  ∀ (I Y : Type) (R : I → Y → Prop),
    (∀ i, ∃ a b : Y, a ≠ b ∧ ∀ y, R i y ↔ y = a ∨ y = b) →
    ∃ f : I → Y, ∀ i, R i (f i)

def PairInput (X : Type) := { r : X → X → Prop // SinglePair r }

def UnorderedExtraction : Prop :=
  ∀ X : Type, ∃ pt : PairInput X → X × X,
    ∀ r : PairInput X, r.val (pt r).1 (pt r).2

theorem extraction_iff_binary_selection : UnorderedExtraction ↔ BinarySelection := by
  constructor
  · intro extract I Y R two
    let r (i : I) (x y : Y) := R i x ∧ R i y ∧ x ≠ y
    have pairs (i : I) : SinglePair (r i) := by
      obtain ⟨a, b, hab, hr⟩ := two i
      refine ⟨a, b, hab, fun x y => ⟨?_, ?_⟩⟩
      · rintro ⟨hx, hy, hn⟩
        rcases (hr x).mp hx with ex | ex <;> rcases (hr y).mp hy with ey | ey
        · exact False.elim (hn (ex.trans ey.symm))
        · exact Or.inl ⟨ex, ey⟩
        · exact Or.inr ⟨ex, ey⟩
        · exact False.elim (hn (ex.trans ey.symm))
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> rw [hx, hy]
        · exact ⟨(hr a).mpr (Or.inl rfl), (hr b).mpr (Or.inr rfl), hab⟩
        · exact ⟨(hr b).mpr (Or.inr rfl), (hr a).mpr (Or.inl rfl), hab.symm⟩
    obtain ⟨pt, hpt⟩ := extract Y
    exact ⟨fun i => (pt ⟨r i, pairs i⟩).1, fun i => (hpt ⟨r i, pairs i⟩).1⟩
  · intro select X
    let R (r : PairInput X) (p : X × X) := r.val p.1 p.2
    apply select (PairInput X) (X × X) R
    intro r
    obtain ⟨a, b, h, pairs⟩ := r.property
    refine ⟨(a, b), (b, a), fun e => h (congrArg Prod.fst e), fun p => ?_⟩
    rcases p with ⟨x, y⟩
    exact (pairs x y).trans (or_congr
      ⟨fun ⟨hx, hy⟩ => Prod.ext hx hy, fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩
      ⟨fun ⟨hx, hy⟩ => Prod.ext hx hy, fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩)

theorem binary_selection_implies_unique_choice : BinarySelection → UniqueChoice := by
  intro select I Y R total unique
  let marked (i : I) (p : Y × Bool) := R i p.1
  have two (i : I) : ∃ a b : Y × Bool, a ≠ b ∧ ∀ p, marked i p ↔ p = a ∨ p = b := by
    obtain ⟨a, h⟩ := total i
    refine ⟨(a, false), (a, true), fun e => Bool.noConfusion (congrArg Prod.snd e), ?_⟩
    rintro ⟨y, b⟩
    constructor
    · intro hy
      have e : y = a := unique i y a hy h
      subst y
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (e | e)
      · change R i y
        rw [show y = a from congrArg Prod.fst e]
        exact h
      · change R i y
        rw [show y = a from congrArg Prod.fst e]
        exact h
  obtain ⟨f, hf⟩ := select I (Y × Bool) marked two
  exact ⟨fun i => (f i).1, hf⟩

/-- The graph of the partner map rules out a singleton and accounts for every end. -/
theorem partner_supported (p : Unpointed) :
    FullSupport (fun x y : p.H => y = p.ends.swap x) ∧
    ¬ (∀ x y : p.H, x = y) := by
  refine ⟨fun x => ⟨p.ends.swap x, rfl⟩, fun same => ?_⟩
  obtain ⟨a, _⟩ := p.ends.oneOrbit
  exact p.ends.free a (same _ _)

theorem rehouse_partner (p : Unpointed) {Y : Type} (j : p.H → Y)
    (inj : ∀ x y, j x = j y → x = y) (x y : p.H) :
    (∃ z, j z = j x ∧ j (p.ends.swap z) = j y) ↔ y = p.ends.swap x := by
  constructor
  · rintro ⟨z, hx, hy⟩
    rw [← inj _ _ hx]
    exact (inj _ _ hy).symm
  · rintro rfl
    exact ⟨x, rfl, rfl⟩

/-- The source of the decisions is explicit. The output is an existence
statement, so propositional orbit coverage can be used in its proof. -/
theorem iso_bool (p : Unpointed) [DecidableEq p.H] : IsIso p boolModel := by
  obtain ⟨a, cover⟩ := p.ends.oneOrbit
  let f (x : p.H) := if x = a then false else true
  let g (b : Bool) := if b then p.ends.swap a else a
  have ha : f a = false := if_pos rfl
  have hb : f (p.ends.swap a) = true := if_neg (p.ends.free a)
  refine ⟨f, g, ?_, ?_, ?_⟩
  · intro x
    rcases cover x with hx | hx
    · rw [hx, ha]
      rfl
    · rw [hx, hb]
      rfl
  · intro b
    cases b
    · exact ha
    · exact hb
  · intro x
    rcases cover x with hx | hx
    · rw [hx, ha, hb]
      rfl
    · rw [hx, hb, p.ends.invol, ha]
      rfl

/-- The same selection also supplies the decision needed to reconstruct
pointed initiality. Unique choice is used only for a single-valued label. -/
theorem selection_orients (select : BinarySelection) (p : Unpointed) :
    ∃ a : p.H, Nonempty (DecidableEq p.H) ∧
      Aleph.PointedRelations.Initial (orient p a) := by
  have two (_ : Unit) : ∃ a b : p.H, a ≠ b ∧ ∀ y : p.H, True ↔ y = a ∨ y = b := by
    obtain ⟨a, ha⟩ := p.ends.oneOrbit
    exact ⟨a, p.ends.swap a, (p.ends.free a).symm, fun y => ⟨fun _ => ha y, fun _ => trivial⟩⟩
  obtain ⟨chooseEnd, _⟩ := select Unit p.H (fun _ _ => True) two
  let a := chooseEnd ()
  have cover : ∀ x : p.H, x = a ∨ x = p.ends.swap a := by
    obtain ⟨c, hc⟩ := p.ends.oneOrbit
    rcases hc a with e | e
    · rw [e]
      exact hc
    · rw [e, p.ends.invol]
      exact fun x => (hc x).symm
  let label (x : p.H) (b : Bool) := x = if b then p.ends.swap a else a
  have total (x : p.H) : ∃ b, label x b :=
    (cover x).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  have single (x : p.H) (b c : Bool) (hb : label x b) (hc : label x c) : b = c := by
    cases b <;> cases c
    · rfl
    · exact False.elim (p.ends.free a (hc.symm.trans hb))
    · exact False.elim (p.ends.free a (hb.symm.trans hc))
    · rfl
  obtain ⟨f, hf⟩ := binary_selection_implies_unique_choice select p.H Bool label total single
  let decideEq : DecidableEq p.H := fun x y =>
    if e : f x = f y then
      isTrue (by
        have hx := hf x
        have hy := hf y
        change x = (if f x then p.ends.swap a else a) at hx
        change y = (if f y then p.ends.swap a else a) at hy
        rw [e] at hx
        exact hx.trans hy.symm)
    else isFalse (fun h => e (congrArg f h))
  exact ⟨a, ⟨decideEq⟩, @orient_initial p decideEq a⟩
end Unnamed

#print axioms Unnamed.occurrence_forgets_labels
#print axioms Unnamed.occurrence_iff_ends
#print axioms Unnamed.relation_iff_ends
#print axioms Unnamed.unique_occurrence
#print axioms Unnamed.raw_maps_not_unique
#print axioms Unnamed.unique_map_class
#print axioms Unnamed.no_invariant_selection
#print axioms Unnamed.orient_initial
#print axioms Unnamed.oriented_iso_oneOcc
#print axioms Unnamed.extraction_iff_binary_selection
#print axioms Unnamed.binary_selection_implies_unique_choice
#print axioms Unnamed.partner_supported
#print axioms Unnamed.rehouse_partner
#print axioms Unnamed.iso_bool
#print axioms Unnamed.selection_orients

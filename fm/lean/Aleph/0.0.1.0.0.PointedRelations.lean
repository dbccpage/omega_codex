import Aleph.«0.0.0.0.2.Relation»

/-!
# Aleph.«0.0.1.0.0.PointedRelations» — mark frame, two ends, and pointed initiality

AuthorityEffect: None.

Pre-Genesis restated over Lean core:
* the boundary frame `<>` is received only as the exact bytes `[0x3C, 0x3E]`;
* a floor with two ends is a free involution with one orbit, and it gives a
  two-point carrier;
* the inscription `<>` alone does not decide whether a carrier has two ends;
* among pointed relations, the directed two-point relation `d2` is initial,
  and the symmetric `s2` has no map to it.

Terms: Lean core (`List UInt8`, `Bool`, `Unit`, structures, `decide`). The
pointed-relation results hold for every pointed relation `T`; no carrier is
fixed in advance.

Source: §0A of `AnomalonCosmos/TheLibraryOfBabel/aleph_001.lean`
(`aleph:sec_0A`, from `ANA-000-PREGEN`).
-/

open Aleph.Relation

set_option autoImplicit false

namespace Aleph.PointedRelations

/-- The one receipt the frame can produce. -/
inductive Receipt where
  | mark
  deriving DecidableEq, Repr

/-- The bytes of the frame `<>`. -/
def markBytes : List UInt8 := [0x3C, 0x3E]

/-- Receive a frame: only the exact mark bytes give a receipt. -/
def receive (frame : List UInt8) : Option Receipt :=
  if frame = markBytes then some .mark else none

/-- A frame is received exactly when it is the mark bytes. -/
theorem receive_exact (frame : List UInt8) :
    receive frame = some .mark ↔ frame = markBytes := by
  unfold receive
  by_cases h : frame = markBytes
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    constructor
    · intro bad
      nomatch bad
    · intro eq
      exact False.elim (h eq)

/-- A near-miss frame `<?` is refused. -/
theorem malformed_refused : receive [0x3C, 0x3F] = none := by decide

/-- A floor with two ends: a free involution with a single orbit. -/
structure Ends (X : Type) where
  swap : X → X
  invol : ∀ x, swap (swap x) = x
  free : ∀ x, swap x ≠ x
  oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a

/-- A carrier with exactly two distinct points. -/
def TwoPointCarrier (X : Type) : Prop :=
  ∃ a b : X, a ≠ b ∧ ∀ x : X, x = a ∨ x = b

/-- A floor with two ends has a two-point carrier. -/
theorem floor_has_two_ends {X : Type} (ends : Ends X) : TwoPointCarrier X := by
  obtain ⟨a, cover⟩ := ends.oneOrbit
  exact ⟨a, ends.swap a, (ends.free a).symm, cover⟩

/-- `Bool` with `not` is a floor with two ends. -/
def boolEnds : Ends Bool := ⟨Bool.not, by decide, by decide, ⟨false, by decide⟩⟩

/-- `Unit` has no floor with two ends. -/
theorem unit_no_ends : ¬ Nonempty (Ends Unit) :=
  fun ⟨e⟩ => e.free () rfl

/-- The inscription alone does not decide whether a carrier has two ends
(a string-only classifier cannot distinguish `Unit` from `Bool`). -/
theorem inscription_underdetermines_floor :
    ¬ ∃ classify : String → Bool,
      ∀ X : Type, classify "<>" = true ↔ Nonempty (Ends X) := by
  intro ⟨classify, correct⟩
  exact unit_no_ends ((correct Unit).mp ((correct Bool).mpr ⟨boolEnds⟩))

/-- A pointed relation: a carrier, a relation, and one witnessed pair. -/
structure PtdRel where
  X : Type
  r : X → X → Prop
  a : X
  b : X
  w : r a b

/-- A map of pointed relations: keeps both points and the relation. -/
structure Hom (P Q : PtdRel) where
  f : P.X → Q.X
  ha : f P.a = Q.a
  hb : f P.b = Q.b
  hr : ∀ x y, P.r x y → Q.r (f x) (f y)

/-- Two maps with the same underlying function are equal. -/
theorem hom_ext {P Q : PtdRel} {h k : Hom P Q} (e : h.f = k.f) : h = k := by
  cases h; cases k; cases e; rfl

/-- A pointed relation with exactly one map to every pointed relation. -/
def Initial (P : PtdRel) : Prop :=
  ∀ T : PtdRel, ∃ h : Hom P T, ∀ h' : Hom P T, h' = h

/-- The directed two-point relation: only `false → true`. -/
abbrev D2 := Aleph.Relation.directed

/-- The symmetric two-point relation. -/
def S2 (x y : Bool) : Prop := (x = false ∧ y = true) ∨ (x = true ∧ y = false)

/-- `d2`: the directed pair, pointed at `false → true`. -/
def d2 : PtdRel := ⟨Bool, D2, false, true, ⟨rfl, rfl⟩⟩

/-- `s2`: the symmetric pair, pointed at `false → true`. -/
def s2 : PtdRel := ⟨Bool, S2, false, true, Or.inl ⟨rfl, rfl⟩⟩

/-- `d2` is initial among pointed relations. -/
theorem d2_initial : Initial d2 := by
  intro T
  refine ⟨⟨fun t => cond t T.b T.a, rfl, rfl, ?_⟩, ?_⟩
  · intro x y hxy
    obtain ⟨hx, hy⟩ := hxy
    subst hx; subst hy
    exact T.w
  · intro h'
    apply hom_ext
    funext t
    cases t with
    | false => exact h'.ha
    | true => exact h'.hb

/-- Into an irreflexive target, the map out of `d2` keeps the two ends apart. -/
theorem d2_map_injective {T : PtdRel} (hT : Irrefl T.r) (h : Hom d2 T) :
    ∀ x y : Bool, h.f x = h.f y → x = y := by
  have hne : T.a ≠ T.b := fun e => hT T.a (e ▸ T.w)
  intro x y hxy
  cases x <;> cases y
  · rfl
  · exact absurd ((h.ha.symm.trans hxy).trans h.hb) hne
  · exact absurd ((h.hb.symm.trans hxy).trans h.ha) (fun e => hne e.symm)
  · rfl

/-- The symmetric pair has no map to the directed pair. -/
theorem s2_no_hom_to_d2 : ¬ Nonempty (Hom s2 d2) := by
  intro ⟨h⟩
  have hedge : D2 (h.f true) (h.f false) := h.hr true false (Or.inr ⟨rfl, rfl⟩)
  have h2 : h.f true = true := h.hb
  rw [hedge.1] at h2
  exact Bool.noConfusion h2

#print axioms receive_exact
#print axioms malformed_refused
#print axioms floor_has_two_ends
#print axioms unit_no_ends
#print axioms inscription_underdetermines_floor
#print axioms hom_ext
#print axioms d2_initial
#print axioms d2_map_injective
#print axioms s2_no_hom_to_d2

end Aleph.PointedRelations

/-! ## Public theorem axiom census -/

#print axioms Aleph.PointedRelations.d2_initial
#print axioms Aleph.PointedRelations.d2_map_injective
#print axioms Aleph.PointedRelations.floor_has_two_ends
#print axioms Aleph.PointedRelations.hom_ext
#print axioms Aleph.PointedRelations.inscription_underdetermines_floor
#print axioms Aleph.PointedRelations.malformed_refused
#print axioms Aleph.PointedRelations.receive_exact
#print axioms Aleph.PointedRelations.s2_no_hom_to_d2
#print axioms Aleph.PointedRelations.unit_no_ends

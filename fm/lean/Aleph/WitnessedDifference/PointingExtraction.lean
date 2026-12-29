import WitnessedDifference.LocatedCellPrices

/-!
# PointingExtraction: the pointing of a single-edge relation, as data

New statements, core only. No legacy Lean is reconstructed here. PointingFloor (DER-331)
carries the propositional half (`pointing_of_single_edge`: a pointing of a single-edge
relation is determined by the relation) and records as open whether the pointing can be
produced as data. This module prices that step.

Layer: formal distinction throughout. Nothing here is an operational specification or a
performed witnessing.

Prior work this module leans on and does not restate: `Irrefl` of NineReadings (DER-103);
`edge`, `edge_holds`, `qRel` of PointingFloor (DER-331); `UniqueChoiceBool` of
LocatedCellPrices.

Content.
* A relation is single-edge when it relates exactly one ordered pair of distinct points
  (`SingleEdge`, a proposition). Such a relation is irreflexive and its pair is unique
  (`singleEdge_irrefl`, `singleEdge_pair_unique`); the least relation on a pair of distinct
  points is single-edge (`singleEdge_edge`).
* The price. `PointingExtraction` says: on every carrier there is a function from the
  single-edge relations to ordered pairs that returns a related pair. It is equivalent to
  unique choice, the principle that a total single-valued relation between two types is the
  graph of a function (`pointingExtraction_iff_uniqueChoice`). Unique choice gives unique
  choice into `Bool` (`uniqueChoice_bool`).
* Where nothing is paid. In the occurrence-first signature the pointing is already data: a
  quiver with one occurrence relates exactly the pair of its two end values
  (`one_occurrence_pointing`), and that relation is single-edge exactly when the two ends
  differ (`one_occurrence_singleEdge_iff`). For a relation given by a Boolean table on a
  carrier with a supplied enumeration, a search returns the pair
  (`firstEdge_finds`, `firstEdge_is_pointing`).

Supplied, not derived: the host (Lean core). `UniqueChoice` and `PointingExtraction` are
definitions; each occurs only as one side of an equivalence or as an explicit hypothesis.

Not claimed. The pointing is not produced as data from a single-edge relation given only as
a proposition-valued relation. Nothing here says unique choice fails or is unprovable in
the host. The unordered case (a symmetric relation with one unordered pair) is not treated;
`direction_not_recovered` of DER-331 covers the loss of direction. No minimum or lower
bound is claimed.
-/

namespace WitnessedDifference.PointingExtraction

open WitnessedDifference.NineReadings (Irrefl)
open WitnessedDifference.PointingFloor (edge edge_holds qRel)
open WitnessedDifference.LocatedCellPrices (UniqueChoiceBool)

/-- The relation relates exactly one ordered pair, of distinct points. -/
def SingleEdge {X : Type} (r : X → X → Prop) : Prop :=
  ∃ a b : X, a ≠ b ∧ ∀ x y, r x y ↔ x = a ∧ y = b

/-- Unique choice: a total, single-valued relation is the graph of a function. -/
def UniqueChoice : Prop :=
  ∀ (X Y : Type) (R : X → Y → Prop), (∀ x, ∃ y, R x y) →
    (∀ x y y', R x y → R x y' → y = y') → ∃ f : X → Y, ∀ x, R x (f x)

/-- On every carrier, a function from single-edge relations to a related ordered pair. -/
def PointingExtraction : Prop :=
  ∀ X : Type, ∃ pt : { r : X → X → Prop // SingleEdge r } → X × X,
    ∀ r : { r : X → X → Prop // SingleEdge r }, r.1 (pt r).1 (pt r).2

theorem singleEdge_irrefl {X : Type} (r : X → X → Prop) (h : SingleEdge r) : Irrefl r := by
  obtain ⟨a, b, hne, hr⟩ := h
  intro x hx
  obtain ⟨e1, e2⟩ := (hr x x).mp hx
  exact hne (e1.symm.trans e2)

theorem singleEdge_pair_unique {X : Type} (r : X → X → Prop) (h : SingleEdge r)
    (a b a' b' : X) (h1 : r a b) (h2 : r a' b') : a = a' ∧ b = b' := by
  obtain ⟨c, d, _, hr⟩ := h
  obtain ⟨e1, e2⟩ := (hr a b).mp h1
  obtain ⟨e1', e2'⟩ := (hr a' b').mp h2
  exact ⟨e1.trans e1'.symm, e2.trans e2'.symm⟩

theorem singleEdge_edge {X : Type} (a b : X) (h : a ≠ b) : SingleEdge (edge a b) :=
  ⟨a, b, h, fun _ _ => Iff.rfl⟩

/-! ## The price -/

theorem pointingExtraction_of_uniqueChoice : UniqueChoice → PointingExtraction := by
  intro uc X
  refine uc { r : X → X → Prop // SingleEdge r } (X × X) (fun r p => r.1 p.1 p.2) ?_ ?_
  · intro r
    obtain ⟨a, b, _, h⟩ := r.2
    exact ⟨(a, b), (h a b).mpr ⟨rfl, rfl⟩⟩
  · intro r p p' h1 h2
    obtain ⟨e1, e2⟩ := singleEdge_pair_unique r.1 r.2 p.1 p.2 p'.1 p'.2 h1 h2
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := p'
    have e1' : p1 = q1 := e1
    have e2' : p2 = q2 := e2
    rw [e1', e2']

/-- The relation on `Option Y` with the single edge from `none` to the value that `R`
assigns to `x`. -/
def optR {X Y : Type} (R : X → Y → Prop) (x : X) : Option Y → Option Y → Prop :=
  fun u v => u = none ∧ ∃ y, v = some y ∧ R x y

theorem optR_singleEdge {X Y : Type} (R : X → Y → Prop) (htot : ∀ x, ∃ y, R x y)
    (huniq : ∀ x y y', R x y → R x y' → y = y') (x : X) : SingleEdge (optR R x) := by
  obtain ⟨y, hy⟩ := htot x
  refine ⟨none, some y, fun e => (nomatch e), fun u v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨hu, y', hv, hR⟩ := h
    exact ⟨hu, by rw [hv, huniq x y' y hR hy]⟩
  · exact ⟨h.1, y, h.2, hy⟩

/-- The value of an option known to be a `some`. The `none` case is closed by the
proposition; no default value is used. -/
def getSome {Y : Type} : (v : Option Y) → (∃ y, v = some y) → Y
  | some y, _ => y
  | none, h => False.elim (h.elim fun _ hy => nomatch hy)

theorem getSome_spec {Y : Type} (v : Option Y) (h : ∃ y, v = some y) :
    v = some (getSome v h) := by
  cases v with
  | some y => rfl
  | none => exact (h.elim fun _ hy => nomatch hy)

theorem uniqueChoice_of_pointingExtraction : PointingExtraction → UniqueChoice := by
  intro hp X Y R htot huniq
  obtain ⟨pt, hpt⟩ := hp (Option Y)
  have hx : ∀ x, ∃ y, (pt ⟨optR R x, optR_singleEdge R htot huniq x⟩).2 = some y ∧ R x y :=
    fun x => (hpt ⟨optR R x, optR_singleEdge R htot huniq x⟩).2
  refine ⟨fun x => getSome (pt ⟨optR R x, optR_singleEdge R htot huniq x⟩).2
    ((hx x).elim fun y hy => ⟨y, hy.1⟩), fun x => ?_⟩
  obtain ⟨y, hy, hR⟩ := hx x
  have hs := getSome_spec (pt ⟨optR R x, optR_singleEdge R htot huniq x⟩).2 ⟨y, hy⟩
  have e : y = getSome (pt ⟨optR R x, optR_singleEdge R htot huniq x⟩).2 ⟨y, hy⟩ :=
    Option.some.inj (hy.symm.trans hs)
  show R x (getSome (pt ⟨optR R x, optR_singleEdge R htot huniq x⟩).2 ⟨y, hy⟩)
  rw [← e]
  exact hR

/-- **Producing the pointing of a single-edge relation as data is unique choice.** -/
theorem pointingExtraction_iff_uniqueChoice : PointingExtraction ↔ UniqueChoice :=
  ⟨uniqueChoice_of_pointingExtraction, pointingExtraction_of_uniqueChoice⟩

theorem uniqueChoice_bool : UniqueChoice → UniqueChoiceBool := fun h X R => h X Bool R

/-! ## Where nothing is paid -/

/-- A quiver with one occurrence relates exactly the pair of its two end values. -/
theorem one_occurrence_pointing {V : Type} (s t : Unit → V) (x y : V) :
    qRel s t x y ↔ x = s () ∧ y = t () :=
  ⟨fun ⟨_, h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun h => ⟨(), h.1.symm, h.2.symm⟩⟩

theorem one_occurrence_singleEdge_iff {V : Type} (s t : Unit → V) :
    SingleEdge (qRel s t) ↔ s () ≠ t () := by
  constructor
  · intro h e
    exact singleEdge_irrefl _ h (s ()) ⟨(), rfl, e.symm⟩
  · intro h
    exact ⟨s (), t (), h, one_occurrence_pointing s t⟩

/-- All ordered pairs over an enumeration. -/
def pairs {X : Type} (l : List X) : List (X × X) :=
  l.flatMap fun x => l.map fun y => (x, y)

/-- The first pair of the enumeration at which the table is `true`. -/
def firstEdge {X : Type} (g : X → X → Bool) (l : List X) : Option (X × X) :=
  (pairs l).find? fun p => g p.1 p.2

theorem mem_pairs {X : Type} (l : List X) (hl : ∀ x, x ∈ l) (a b : X) : (a, b) ∈ pairs l :=
  List.mem_flatMap.mpr ⟨a, hl a, List.mem_map.mpr ⟨b, hl b, rfl⟩⟩

/-- On an enumerated carrier, a Boolean table with some `true` entry has one found by
search. -/
theorem firstEdge_finds {X : Type} (g : X → X → Bool) (l : List X) (hl : ∀ x, x ∈ l)
    (h : ∃ a b, g a b = true) : ∃ p, firstEdge g l = some p ∧ g p.1 p.2 = true := by
  obtain ⟨a, b, hab⟩ := h
  cases hfe : firstEdge g l with
  | none =>
    have h2 : (pairs l).find? (fun p => g p.1 p.2) = none := hfe
    have hnone := List.find?_eq_none.mp h2 (a, b) (mem_pairs l hl a b)
    exact absurd hab hnone
  | some p =>
    have h2 : (pairs l).find? (fun p => g p.1 p.2) = some p := hfe
    have h3 := List.find?_some h2
    exact ⟨p, rfl, h3⟩

/-- For a table with exactly one `true` entry the search returns that pair. -/
theorem firstEdge_is_pointing {X : Type} (g : X → X → Bool) (l : List X) (hl : ∀ x, x ∈ l)
    (a b : X) (hs : ∀ x y, g x y = true ↔ x = a ∧ y = b) : firstEdge g l = some (a, b) := by
  obtain ⟨p, hp, hg⟩ := firstEdge_finds g l hl ⟨a, b, (hs a b).mpr ⟨rfl, rfl⟩⟩
  obtain ⟨e1, e2⟩ := (hs p.1 p.2).mp hg
  obtain ⟨p1, p2⟩ := p
  have e1' : p1 = a := e1
  have e2' : p2 = b := e2
  rw [hp, e1', e2']

end WitnessedDifference.PointingExtraction

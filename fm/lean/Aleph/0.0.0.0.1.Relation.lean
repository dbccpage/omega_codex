import Aleph.«0.0.0.0.0.Mark»

/-!
# Aleph.Relation — one relational interface

AuthorityEffect: None.

`ofComparison` builds a relation from a supplied comparison and a supplied
criterion. `trivialOnMark` is the instance on the mark presentation: the
comparison returns the token, and the criterion holds of that token.
Comparison and the criterion are data for that instance, not further carriers.

`Irrefl` is the diagonal condition. `Witnessed` stores an irreflexive relation
and a related pair. The pair is data. `irrefl_witness_ne` states that the
stored endpoints differ.

An irreflexive relation on a subsingleton has no related pair. The mark
presentation is a subsingleton, so it has no `Witnessed` value. Relations on
the empty carrier are irreflexive and symmetric because there is no element
to relate.

The reading address `0.0.0.0.1` is not a parent, not a value of S(n), and not
a dimension.

Terms: the relation, or the comparison and criterion, are supplied. An
arbitrary comparison is not given symmetry or transitivity.
-/

namespace Aleph.Relation

universe u v

/-- A binary relation on a carrier. -/
abbrev On (X : Type u) : Type u := X → X → Prop

/-- Apply a comparison, then a criterion. -/
def ofComparison {X : Type u} {R : Type v} (c : X → X → R) (s : R → Prop) : On X :=
  fun a b => s (c a b)

/-- Mark comparison. Both arguments are discarded. The result is the token. -/
def markComparison (_ _ : Aleph.Mark.Presentation) : Aleph.Mark.Presentation :=
  Aleph.Mark.token

/-- Criterion for the mark comparison. It holds of the token. -/
def markCriterion (_ : Aleph.Mark.Presentation) : Prop := True

/-- Trivial relation on the mark presentation. -/
def trivialOnMark : On Aleph.Mark.Presentation :=
  ofComparison markComparison markCriterion

/-- The trivial mark relation holds of every supplied pair of tokens. -/
theorem trivialOnMark_holds (a b : Aleph.Mark.Presentation) : trivialOnMark a b :=
  True.intro

/-- The mark comparison returns the token. Both arguments are discarded. -/
theorem markComparison_const (a b : Aleph.Mark.Presentation) :
    markComparison a b = Aleph.Mark.token :=
  rfl

/-- No element is related to itself. -/
def Irrefl {α : Type u} (r : On α) : Prop := ∀ x, ¬ r x x

/-- The relation reads the same in both directions. -/
def Symm {α : Type u} (r : On α) : Prop := ∀ x y, r x y → r y x

/-- The endpoints of a related pair of an irreflexive relation differ. -/
theorem irrefl_witness_ne {α : Type u} {r : On α} (h : Irrefl r) {a b : α}
    (hab : r a b) : a ≠ b := by
  intro e
  subst e
  exact h a hab

/-- Irreflexive relation with a related pair stored as data. -/
structure Witnessed (α : Type u) where
  r : On α
  irrefl : Irrefl r
  left : α
  right : α
  holds : r left right

/-- The stored endpoints of a witnessed irreflexive relation differ. -/
theorem witnessed_endpoints_ne {α : Type u} (w : Witnessed α) : w.left ≠ w.right :=
  irrefl_witness_ne w.irrefl w.holds

/-- An irreflexive relation on a subsingleton has no related pair. -/
theorem subsingleton_irrefl_no_pair {α : Type u} [Subsingleton α] (r : On α)
    (h : Irrefl r) : ¬ ∃ a b, r a b :=
  fun ⟨a, b, hab⟩ => irrefl_witness_ne h hab (Subsingleton.elim a b)

/-- The mark presentation has no witnessed irreflexive relation. -/
theorem mark_no_witnessed : ¬ Nonempty (Witnessed Aleph.Mark.Presentation) := by
  intro ⟨w⟩
  exact subsingleton_irrefl_no_pair w.r w.irrefl ⟨w.left, w.right, w.holds⟩

/-- Every relation on the empty carrier is irreflexive. -/
theorem empty_irrefl (r : On Aleph.EmptyCarrier.Presentation) : Irrefl r :=
  fun x => nomatch x

/-- Every relation on the empty carrier is symmetric. -/
theorem empty_symm (r : On Aleph.EmptyCarrier.Presentation) : Symm r :=
  fun x => nomatch x

/-- Directed pair on `Bool`: `false` relates to `true`, and not the reverse. -/
def directed (x y : Bool) : Prop := x = false ∧ y = true

theorem directed_irrefl : Irrefl directed := by
  intro x hx
  cases x with
  | false => cases hx.2
  | true => cases hx.1

theorem directed_holds : directed false true := ⟨rfl, rfl⟩

#print axioms trivialOnMark_holds
#print axioms markComparison_const
#print axioms irrefl_witness_ne
#print axioms witnessed_endpoints_ne
#print axioms subsingleton_irrefl_no_pair
#print axioms mark_no_witnessed
#print axioms empty_irrefl
#print axioms empty_symm
#print axioms directed_irrefl
#print axioms directed_holds

end Aleph.Relation

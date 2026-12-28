import Aleph.«0.0.0.0.0.PreMark»

/-!
# Aleph.Mark — inhabited one-token presentation

AuthorityEffect: None.

`Presentation` is `Unit`. The one token is `token`. This is not
`Aleph.EmptyCarrier.Presentation`, which is `Empty`. No declaration in this
module identifies the two carriers or sends one to the other.

The reading address `0.0.0.0.0` is not a parent, not a value of S(n), and not
a dimension.

The statements use the Lean host: universes, types, propositions, functions,
equality, constructors, and elimination. The token does not state the host
metatheory.

Terms: `Unit` and `Empty`.

This is a Lean-internal one-token model, not a pre-Lean bottom: the
token is exhibited inside the host, whose universes, inductives, and
identity are terms of every statement here. Anthology copies of this
material under other names are not owners and are not added.
-/

namespace Aleph.EmptyCarrier

/-- Empty carrier. Not `Aleph.Mark.Presentation`. -/
abbrev Presentation : Type := Empty

/-- A property of an empty-carrier element has no case to check. -/
theorem nothing_required (P : Presentation → Prop) (h : Presentation) : P h :=
  nomatch h

/-- No pair stands in a relation on the empty carrier. -/
theorem no_witness (r : Presentation → Presentation → Prop) : ¬ ∃ a b, r a b :=
  fun ⟨a, _, _⟩ => nomatch a

/-- The empty carrier cannot receive a function from the singleton. -/
theorem no_report_in_empty_expr : ¬ Nonempty (Unit → Empty) := by
  rintro ⟨rep⟩
  exact nomatch (rep ())

/-- No element belongs to the empty carrier (vacuous regardless of `[]`;
the list membership premise is unused). -/
theorem empty_list_holds_no_report : ¬ ∃ r : Empty, r ∈ ([] : List Empty) := by
  intro ⟨r, _⟩
  exact nomatch r

#print axioms no_report_in_empty_expr
#print axioms empty_list_holds_no_report

end Aleph.EmptyCarrier

namespace Aleph.Mark

/-- Inhabited one-token presentation. -/
abbrev Presentation : Type := Unit

/-- The one token. -/
def token : Presentation := ()

/-- The presentation has one element. -/
theorem token_unique (a b : Presentation) : a = b := by
  cases a
  cases b
  rfl

/-- The presentation does not supply two distinct cases. -/
theorem no_two_cases : ¬ ∃ a b : Presentation, a ≠ b :=
  fun ⟨a, b, h⟩ => h (token_unique a b)

/-- The mark presentation is not the empty carrier. -/
theorem presentation_not_empty_carrier :
    Presentation ≠ Aleph.EmptyCarrier.Presentation :=
  fun h => nomatch (cast h token)

#print axioms token_unique
#print axioms no_two_cases
#print axioms presentation_not_empty_carrier
#print axioms Aleph.EmptyCarrier.nothing_required
#print axioms Aleph.EmptyCarrier.no_witness

/-- A named slot is supplied here. Uniform reading can now specialize. -/
theorem only_read (r : PreMark.Read Presentation) (h : PreMark.Natural r)
    (X : Type) (a : Presentation → X) : r X a = a token :=
  (PreMark.representation r h X a).trans (congrArg a (token_unique _ _))

#print axioms only_read

end Aleph.Mark

/-!
# Aleph.PreMark — reading before a named token

AuthorityEffect: None.

A local input shape S may be empty. A uniform way to read a value of
every result type from an S-indexed input already selects a position.
This uses host Type, functions, identity and equality. It does not generate S.
The definition supplies the slot model used by the mark below.

Terms (host, priced): Lean `Type` (monomorphic, not `Type u`), `Prop`,
dependent functions, identity/`Eq`, and the inductives `Empty`, `Unit`,
and `Bool` (`noAnonymousChoice` uses `Bool`/`Bool.not` as a two-element
diagnostic carrier). This is a Lean-internal model of reading before a
named token, not a pre-Lean bottom: `Read S` already takes the shape `S`
and the universe as terms.
-/
set_option autoImplicit false

namespace Aleph.PreMark

abbrev Read (S : Type) := (X : Type) → (S → X) → X

def Natural {S : Type} (r : Read S) : Prop :=
  ∀ (X Y : Type) (f : X → Y) (a : S → X), r Y (fun i => f (a i)) = f (r X a)

def atSlot {S : Type} (s : S) : Read S := fun _ a => a s

theorem atSlot_natural {S : Type} (s : S) : Natural (atSlot s) :=
  fun _ _ _ _ => rfl

theorem representation {S : Type} (r : Read S) (h : Natural r)
    (X : Type) (a : S → X) : r X a = a (r S id) :=
  h S X a id

/-- Any uniform reader names a slot by reading the identity family. -/
theorem slot_exists {S : Type} (r : Read S) : Nonempty S := ⟨r S id⟩

/-- Evaluation at two slots agrees on every family only if the slots coincide. -/
theorem slot_unique {S : Type} {s t : S}
    (h : ∀ (X : Type) (a : S → X), atSlot s X a = atSlot t X a) : s = t :=
  h S id

/-- Natural readers exist exactly when there is a slot. The forward
direction uses the reader alone. -/
theorem possible (S : Type) : (∃ r : Read S, Natural r) ↔ Nonempty S := by
  constructor
  · rintro ⟨r, _⟩
    exact slot_exists r
  · rintro ⟨s⟩
    exact ⟨atSlot s, atSlot_natural s⟩

-- Even for Bool, a choice cannot be invariant under swapping the inputs.
theorem noAnonymousChoice (r : Read Bool) (h : Natural r) :
    r Bool Bool.not ≠ r Bool id := by
  rw [representation r h Bool Bool.not]
  cases r Bool id <;> decide

theorem no_empty_reader (r : Read Empty) : False := nomatch (r Empty id)

#print axioms atSlot_natural
#print axioms slot_exists
#print axioms slot_unique
#print axioms no_empty_reader
#print axioms representation
#print axioms possible
#print axioms noAnonymousChoice

end Aleph.PreMark

/-!
# Aleph.Mark — inhabited one-token presentation

AuthorityEffect: None.

`Aleph.Mark.Presentation` is `Unit`, with one token.
`Aleph.EmptyCarrier.Presentation` is `Empty` and admits no token.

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

/-- The singleton has no map into the empty carrier. -/
theorem no_report_in_empty_expr : ¬ Nonempty (Unit → Empty) :=
  fun ⟨report⟩ => nomatch (report ())

/-- There is no report value on the empty carrier. -/
theorem empty_list_holds_no_report : ¬ Nonempty Presentation :=
  fun ⟨report⟩ => nomatch report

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

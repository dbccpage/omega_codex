import Init

/-!
# One — a host reading under the refusals

AuthorityEffect: None.

The saying is the sentence "There is simply One." This file does not give
that sentence a denotation. The constructors below are host labels for a
fixed comparison class of encodings, and for the items those encodings put
back into use.

The fieldless structure is one encoding in that class. In this host it is a
subsingleton, and it transports along `Unit`. That is machinery of
expression. It is not the saying, and it is not a reason to continue.

`HostMark` repeats the pattern of `Aleph.Mark.token_unique` and
`Aleph.Mark.no_two_cases` in `fm/lean/Aleph/0.0.0.0.0.Mark.lean`. This
package does not import Aleph. The restatement is about that encoding. It
does not derive the encoding from the saying.

No constructor of `Consequence` is entered. A constructor would be a
consequence admitted in order to continue.
-/

namespace OneReading

/-! ## Refusal labels and the comparison class -/

inductive Refused where
  | container
  | space
  | time
  | distance
  | dimension
  | metric
  | object
  | name
  | number
  | set
  | typeCarrier
  | category
  | observer
  | witness
  | participant
  | inside
  | outside
  | here
  | there
  | before
  | after
  | now
  | identity
  | difference
  | relation
  | us
  | you
  | i
  | singleton
  | totality
  | substance
  | state
  | unityOfParts
  deriving DecidableEq, Repr

/-- Encodings examined in this file. The saying is not one of them. -/
inductive Reading where
  | fieldlessCarrier
  | emptyCarrier
  | numeralOne
  | singleton
  | terminal
  | totality
  | substance
  | state
  | unityOfParts
  | alephMark
  | trivialRelation
  | directedOnBool
  deriving DecidableEq, Repr

/-- Items each encoding puts back into use.

Task: name the refused items a listed encoding uses.
Comparison class: the twelve constructors of `Reading`.
Cost measure: the length of this list. The bound below is for this class only.
-/
def exposed : Reading → List Refused
  | .fieldlessCarrier => [.typeCarrier, .name, .object, .identity]
  | .emptyCarrier => [.typeCarrier, .name, .container]
  | .numeralOne => [.number, .name]
  | .singleton => [.set, .singleton, .object, .identity]
  | .terminal => [.category, .object, .identity]
  | .totality => [.totality, .object]
  | .substance => [.substance, .object]
  | .state => [.state, .object]
  | .unityOfParts => [.unityOfParts, .object, .relation]
  | .alephMark => [.typeCarrier, .name, .object, .identity]
  | .trivialRelation => [.relation, .typeCarrier, .name]
  | .directedOnBool => [.difference, .relation, .typeCarrier, .name]

def minExposure : Nat := 2

theorem exposure_at_least (r : Reading) : minExposure ≤ (exposed r).length := by
  cases r <;> decide

theorem exposure_attained :
    (exposed Reading.numeralOne).length = minExposure ∧
    (exposed Reading.totality).length = minExposure := by
  decide

theorem numeral_exposes_number_and_name :
    exposed .numeralOne = [.number, .name] := rfl

theorem fieldless_exposes_type_name_object_identity :
    exposed .fieldlessCarrier = [.typeCarrier, .name, .object, .identity] := rfl

theorem aleph_mark_exposes_the_same_four :
    exposed .alephMark = exposed .fieldlessCarrier := rfl

theorem trivial_relation_exposes_relation :
    exposed .trivialRelation = [.relation, .typeCarrier, .name] := rfl

theorem directed_on_bool_exposes_difference :
    exposed .directedOnBool = [.difference, .relation, .typeCarrier, .name] := rfl

/-! ## Grammar of the saying, kept off the encoding list -/

inductive GrammarItem where
  | thereIs
  | theWordOne
  deriving DecidableEq, Repr

def sayingGrammar : List GrammarItem := [.thereIs, .theWordOne]

theorem saying_uses_grammar : sayingGrammar = [.thereIs, .theWordOne] := rfl

theorem saying_grammar_is_nonempty : sayingGrammar ≠ [] := by
  decide

/-! ## No consequence is given a constructor -/

inductive Consequence where

theorem nothing_follows (c : Consequence) : False :=
  nomatch c

/-! ## The fieldless encoding -/

structure Fieldless where

theorem fieldless_unique (a b : Fieldless) : a = b := by
  cases a
  cases b
  rfl

theorem fieldless_no_two_cases : ¬ ∃ a b : Fieldless, a ≠ b :=
  fun ⟨a, b, h⟩ => h (fieldless_unique a b)

theorem fieldless_not_empty : Fieldless ≠ Empty := by
  intro h
  exact nomatch (cast h ({} : Fieldless))

def toUnit : Fieldless → Unit := fun _ => ()

def fromUnit : Unit → Fieldless := fun _ => {}

theorem fieldless_roundtrip (a : Fieldless) : fromUnit (toUnit a) = a :=
  fieldless_unique _ _

theorem unit_roundtrip (a : Unit) : toUnit (fromUnit a) = a := by
  cases a
  rfl

/-- Any two inhabitants of a fieldless carrier agree, and so do any two
inhabitants of `Unit`. This is the host pattern shared with `Aleph.Mark`. -/
theorem fieldless_and_unit_are_subsingletons :
    (∀ a b : Fieldless, a = b) ∧ (∀ a b : Unit, a = b) :=
  ⟨fieldless_unique, fun a b => by cases a; cases b; rfl⟩

theorem fieldless_map_nat_constant (f : Fieldless → Nat) (a b : Fieldless) : f a = f b :=
  congrArg f (fieldless_unique a b)

/-- The constant numeral 0 and the constant numeral 1 are distinct maps.
Constancy does not select 1. -/
theorem numerals_not_fixed :
    (fun _ : Fieldless => (0 : Nat)) ≠ (fun _ : Fieldless => (1 : Nat)) := by
  intro h
  have : (0 : Nat) = 1 := congrFun h {}
  cases this

/-- A constant true report and a constant false report are distinct maps.
The carrier does not select a report. -/
theorem reports_not_fixed :
    (fun _ : Fieldless => true) ≠ (fun _ : Fieldless => false) := by
  intro h
  have : true = false := congrFun h {}
  cases this

def Irrefl {X : Type} (r : X → X → Prop) : Prop :=
  ∀ x, ¬ r x x

theorem fieldless_no_irrefl_witness
    (r : Fieldless → Fieldless → Prop) (irr : Irrefl r) : ¬ ∃ a b, r a b := by
  intro ⟨a, b, hab⟩
  cases fieldless_unique a b
  exact irr a hab

inductive Next where
  | stay
  | continueToMark
  deriving DecidableEq, Repr

/-- Staying and continuing are distinct maps out of the fieldless carrier.
The carrier does not select the mark. -/
theorem continuation_not_fixed :
    (fun _ : Fieldless => Next.stay) ≠ (fun _ : Fieldless => Next.continueToMark) := by
  intro h
  have : Next.stay = Next.continueToMark := congrFun h {}
  cases this

/-! ## Ledger of what this file turns on

The Booleans record a choice. They do not replace `numerals_not_fixed` or
`continuation_not_fixed`. Those two theorems are what show the carrier
does not make the choice.
-/

structure Entered where
  hostTypeTheory : Bool
  hostEquality : Bool
  hostNames : Bool
  fieldlessCarrierAdmitted : Bool
  numeralSelected : Bool
  continuationSelected : Bool
  deriving DecidableEq, Repr

def hostCheck : Entered where
  hostTypeTheory := true
  hostEquality := true
  hostNames := true
  fieldlessCarrierAdmitted := false
  numeralSelected := false
  continuationSelected := false

def withFieldless : Entered :=
  { hostCheck with fieldlessCarrierAdmitted := true }

theorem host_check_selects_neither :
    hostCheck.numeralSelected = false ∧ hostCheck.continuationSelected = false := by
  decide

theorem fieldless_ledger_still_selects_neither :
    withFieldless.fieldlessCarrierAdmitted = true ∧
      withFieldless.numeralSelected = false ∧
        withFieldless.continuationSelected = false := by
  decide

/-! ## Local restatement of the Aleph mark pattern

Source: `fm/lean/Aleph/0.0.0.0.0.Mark.lean`, `token_unique` and
`no_two_cases`. The source sets `Presentation` to `Unit` and says the
statements use the host. This block does the same thing under a local name.
-/

namespace HostMark

abbrev Presentation : Type := Unit

def token : Presentation := ()

theorem token_unique (a b : Presentation) : a = b := by
  cases a
  cases b
  rfl

theorem no_two_cases : ¬ ∃ a b : Presentation, a ≠ b :=
  fun ⟨a, b, h⟩ => h (token_unique a b)

abbrev EmptyPresentation : Type := Empty

theorem presentation_not_empty : Presentation ≠ EmptyPresentation := by
  intro h
  exact nomatch (cast h token)

end HostMark

/-! ## Axiom census requests -/

#print axioms nothing_follows
#print axioms exposure_at_least
#print axioms exposure_attained
#print axioms fieldless_unique
#print axioms fieldless_no_two_cases
#print axioms fieldless_not_empty
#print axioms fieldless_roundtrip
#print axioms unit_roundtrip
#print axioms numerals_not_fixed
#print axioms reports_not_fixed
#print axioms fieldless_no_irrefl_witness
#print axioms continuation_not_fixed
#print axioms host_check_selects_neither
#print axioms fieldless_ledger_still_selects_neither
#print axioms HostMark.token_unique
#print axioms HostMark.no_two_cases
#print axioms HostMark.presentation_not_empty

end OneReading

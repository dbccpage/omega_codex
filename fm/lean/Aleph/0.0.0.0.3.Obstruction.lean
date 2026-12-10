import Aleph.«0.0.0.0.2.Reports»

/-!
# Aleph.Obstruction — witnessed functional obstruction

AuthorityEffect: None.

`O pi need a b` means `pi a = pi b` and `need a ≠ need b`.
`Factors pi need` means some `decode` satisfies `decode (pi a) = need a`
for every source element `a`. A witnessed `O` rules out `Factors` for that
same report and demand.

`Cert` stores the report, the demand, and the pair `a`, `b`. `ExistsPair` is
the proposition that some pair exists. `cert_gives_exists` goes from the
stored pair to that proposition. No declaration produces a `Cert` from
`ExistsPair`.

`cert_to_witnessed` sends one `Cert` to `Aleph.Relation.Witnessed`. The
directed pair on `Bool` is a witnessed irreflexive relation, and it is not
the `O` relation of any report and demand. This module does not state that
every witnessed irreflexive relation is an `O` relation.

On a subsingleton source, `subsingleton_source_no_obstruction` is the
demand-side refusal. It does not use `pi a = pi b`. `O_blocks_factors` and
`occasion_obstruction` use that conjunct.

`empty_source_no_pair` is `Aleph.EmptyCarrier.no_witness` at
`O emptyReport emptyAnswer`. It does not open an `O` pair.
`empty_source_no_factors` states `¬ Factors emptyReport emptyAnswer`.
Its proof applies `Aleph.EmptyCarrier.no_report_in_empty_expr`
to the decoder `Factors` would require. The refusal is the missing
function `Unit → Empty`, not a recovery equation at a source element.

The reading address `0.0.0.0.3` is not a parent, not a value of S(n), and not
a dimension.

Terms: `pi` and `need` are supplied.
-/

namespace Aleph.Obstruction

universe u v w

open Aleph.Report

/-- Equal report and unequal demand at a supplied pair. -/
abbrev O {X : Type u} {R : Type v} {Q : Type w} (pi : Report X R) (need : Demand X Q) (a b : X) : Prop :=
  pi a = pi b ∧ need a ≠ need b

/-- A pair agrees under the supplied report relation and fails the supplied need relation. -/
def RelWitness {X : Type u} {R : Type v} {Q : Type w}
    (rr : Relation.On R) (rq : Relation.On Q) (pi : Report X R) (need : Demand X Q) :
    Relation.On X := fun a b => rr (pi a) (pi b) ∧ ¬ rq (need a) (need b)

section RelWitnessLaws

variable {X : Type u} {R : Type v} {Q : Type w} {rr : Relation.On R} {rq : Relation.On Q}
    {pi : Report X R} {need : Demand X Q}

theorem relWitness_irrefl (refl : ∀ q, rq q q) : Relation.Irrefl (RelWitness rr rq pi need) :=
  fun x h => h.2 (refl (need x))

theorem relWitness_symm (rs : Relation.Symm rr) (qs : Relation.Symm rq) :
    Relation.Symm (RelWitness rr rq pi need) :=
  fun _ _ h => ⟨rs _ _ h.1, fun rev => h.2 (qs _ _ rev)⟩

/-- A decoder recovering every answer would carry the related reports to related answers. -/
theorem relWitness_blocks_decoder {a b : X} (h : RelWitness rr rq pi need a b)
    (decode : R → Q) (respects : ∀ r s, rr r s → rq (decode r) (decode s)) :
    ¬ ∀ x, decode (pi x) = need x := by
  intro recovers
  apply h.2
  rw [← recovers a, ← recovers b]
  exact respects _ _ h.1

theorem relWitness_eq_iff {a b : X} : RelWitness Eq Eq pi need a b ↔ O pi need a b := Iff.rfl

end RelWitnessLaws

/-- Some decoder recovers the demand from the report at every source element. -/
abbrev Factors {X : Type u} {R : Type v} {Q : Type w} (pi : Report X R) (need : Demand X Q) : Prop :=
  ∃ d : R → Q, ∀ a, d (pi a) = need a

/-- A witnessed `O` rules out a decoder for that report and demand. -/
theorem O_blocks_factors {X : Type u} {R : Type v} {Q : Type w} (pi : Report X R) (need : Demand X Q)
    {a b : X} (h : O pi need a b) : ¬ Factors pi need :=
  fun ⟨d, hd⟩ =>
    h.2 ((hd a).symm.trans ((congrArg d h.1).trans (hd b)))

/-- No source element meets `O` with itself. -/
theorem O_irrefl {X : Type u} {R : Type v} {Q : Type w} (pi : Report X R) (need : Demand X Q) (a : X) :
    ¬ O pi need a a :=
  fun h => h.2 rfl

/-- `O` read in the other order is again `O`. -/
theorem O_symm {X : Type u} {R : Type v} {Q : Type w} {pi : Report X R} {need : Demand X Q} {a b : X}
    (h : O pi need a b) : O pi need b a :=
  ⟨h.1.symm, fun e => h.2 e.symm⟩

/-- Demand-side refusal: a subsingleton source supplies no `O` pair.
The proof uses `need a ≠ need b` and `Subsingleton.elim`. It does not use
`pi a = pi b`. `O_blocks_factors` and `occasion_obstruction` use that conjunct. -/
theorem subsingleton_source_no_obstruction {X : Type u} {R : Type v} {Q : Type w} [Subsingleton X]
    (pi : Report X R) (need : Demand X Q) (a b : X) : ¬ O pi need a b :=
  fun h => h.2 (congrArg need (Subsingleton.elim a b))

/-- The mark presentation is a subsingleton source, so it supplies no `O` pair. -/
theorem mark_source_no_obstruction {R : Type v} {Q : Type w}
    (pi : Report Aleph.Mark.Presentation R)
    (need : Demand Aleph.Mark.Presentation Q)
    (a b : Aleph.Mark.Presentation) : ¬ O pi need a b :=
  subsingleton_source_no_obstruction pi need a b

/-- The obstructing pair stored as data, with the report and the demand. -/
structure Cert (X : Type u) (R : Type v) (Q : Type w) where
  pi : Report X R
  need : Demand X Q
  a : X
  b : X
  sameReport : pi a = pi b
  diffNeed : need a ≠ need b

theorem cert_is_O {X : Type u} {R : Type v} {Q : Type w} (c : Cert X R Q) : O c.pi c.need c.a c.b :=
  ⟨c.sameReport, c.diffNeed⟩

/-- The stored pair rules out a decoder for that report and demand. -/
theorem cert_blocks {X : Type u} {R : Type v} {Q : Type w} (c : Cert X R Q) : ¬ Factors c.pi c.need :=
  O_blocks_factors c.pi c.need (cert_is_O c)

/-- A subsingleton source admits no `Cert`. -/
theorem subsingleton_source_no_cert {X : Type u} {R : Type v} {Q : Type w} [Subsingleton X]
    (c : Cert X R Q) : False :=
  subsingleton_source_no_obstruction c.pi c.need c.a c.b (cert_is_O c)

/-- Proposition that some obstructing pair exists. This is not a `Cert`. -/
abbrev ExistsPair {X : Type u} {R : Type v} {Q : Type w} (pi : Report X R) (need : Demand X Q) : Prop :=
  ∃ a b, O pi need a b

theorem cert_gives_exists {X : Type u} {R : Type v} {Q : Type w} (c : Cert X R Q) : ExistsPair c.pi c.need :=
  ⟨c.a, c.b, cert_is_O c⟩

/-- One `Cert` is one witnessed irreflexive relation. -/
def cert_to_witnessed {X : Type u} {R : Type v} {Q : Type w} (c : Cert X R Q) : Aleph.Relation.Witnessed X where
  r := fun a b => O c.pi c.need a b
  irrefl := fun a => O_irrefl c.pi c.need a
  left := c.a
  right := c.b
  holds := cert_is_O c

/-- The occasion report and the case-keeping demand, with the pair stored. -/
def occasionCert : Cert Occasion Aleph.Mark.Presentation Occasion where
  pi := pi
  need := keepCase
  a := .alpha
  b := .omega
  sameReport := report_identifies
  diffNeed := cases_distinct

theorem occasion_obstruction : O pi keepCase .alpha .omega :=
  cert_is_O occasionCert

/-- The directed pair is not the `O` relation of any report and demand. -/
theorem directed_not_obstruction_relation :
    ¬ ∃ (R : Type v) (Q : Type w) (report : Bool → R) (need : Bool → Q),
      ∀ a b, Aleph.Relation.directed a b ↔ O report need a b := by
  intro hex
  have ⟨_, hex1⟩ := hex
  have ⟨_, hex2⟩ := hex1
  have ⟨report, hex3⟩ := hex2
  have ⟨need, href⟩ := hex3
  have hab : O report need false true := (href false true).mp ⟨rfl, rfl⟩
  have hd : Aleph.Relation.directed true false := (href true false).mpr (O_symm hab)
  cases hd.1

/-- Report from the empty carrier into `Unit`. -/
def emptyReport : Report Aleph.EmptyCarrier.Presentation Unit :=
  fun e => nomatch e

/-- Demand from the empty carrier into the empty carrier. -/
def emptyAnswer :
    Demand Aleph.EmptyCarrier.Presentation Aleph.EmptyCarrier.Presentation :=
  id

/-- No empty-carrier element stands in `O emptyReport emptyAnswer`.
This is the empty-carrier fact at that relation, not an opened `O` pair. -/
theorem empty_source_no_pair :
    ¬ ∃ a b, O emptyReport emptyAnswer a b :=
  Aleph.EmptyCarrier.no_witness (fun a b => O emptyReport emptyAnswer a b)

/-- The refusal is the missing function `Unit → Empty`.
It is not a recovery equation at a source element.
The decoder in a `Factors` witness is handed to
`Aleph.EmptyCarrier.no_report_in_empty_expr`. -/
theorem empty_source_no_factors :
    ¬ Factors emptyReport emptyAnswer :=
  fun ⟨d, _⟩ =>
    Aleph.EmptyCarrier.no_report_in_empty_expr ⟨d, True.intro⟩

#print axioms O_blocks_factors
#print axioms relWitness_irrefl
#print axioms relWitness_symm
#print axioms relWitness_blocks_decoder
#print axioms relWitness_eq_iff
#print axioms O_irrefl
#print axioms O_symm
#print axioms subsingleton_source_no_obstruction
#print axioms mark_source_no_obstruction
#print axioms cert_is_O
#print axioms cert_blocks
#print axioms subsingleton_source_no_cert
#print axioms cert_gives_exists
#print axioms occasion_obstruction
#print axioms directed_not_obstruction_relation
#print axioms empty_source_no_pair
#print axioms empty_source_no_factors

end Aleph.Obstruction

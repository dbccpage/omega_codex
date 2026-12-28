import Aleph.«0.0.0.0.2.Reports»
import Aleph.«0.0.0.0.0.MinusOne»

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

universe u v w x y

open Aleph.Report

/-- Equal report and unequal demand at a supplied pair. -/
abbrev O {X : Type u} {R : Type v} {Q : Type w} (pi : Report X R) (need : Demand X Q) (a b : X) : Prop :=
  pi a = pi b ∧ need a ≠ need b

def CriterionO {X : Type u} {R : Type v} {A : Type w} {Q : Type x}
    (compare : X → X → R) (judge : A → R → Prop) (criterion : A)
    (need : Demand X Q) (a b : X) : Prop :=
  Relation.SameAt compare judge criterion a b ∧ need a ≠ need b

theorem O_iff_equality_criterion {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) (a b : X) :
    O pi need a b ↔ CriterionO (fun x y => (pi x, pi y))
      (fun (_ : Unit) (pair : R × R) => pair.1 = pair.2) () need a b := by
  simp [O, CriterionO, Relation.SameAt]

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

theorem criterionO_blocks_factors {X : Type u} {R : Type v} {A : Type w} {Q : Type x} {Y : Type y}
    (compare : X → X → R) (judge : A → R → Prop) (criterion : A)
    (need : Demand X Q) (report : Report X Y)
    (sound : ∀ a b, Relation.SameAt compare judge criterion a b → report a = report b)
    {a b : X} (h : CriterionO compare judge criterion need a b) : ¬ Factors report need := by
  rintro ⟨decode, recovers⟩
  obtain ⟨hsame, hneed⟩ := h
  exact hneed ((recovers a).symm.trans ((congrArg decode (sound a b hsame)).trans (recovers b)))

/-- Two source cases represent the same realized report when `pi` identifies them. -/
def ReportKernel {X : Type u} {R : Type v} (pi : Report X R) : Setoid X where
  r := fun a b => pi a = pi b
  iseqv := {
    refl := fun _ => rfl
    symm := fun {_ _} h => Eq.symm h
    trans := fun {_ _ _} h₁ h₂ => Eq.trans h₁ h₂
  }

/-- The report fiber quotient contains only reports realized by source cases. -/
abbrev RealizedReportFiber {X : Type u} {R : Type v} (pi : Report X R) :=
  Quotient (ReportKernel pi)

/-- Fiber constancy is exactly the condition that a demand descend to realized reports. -/
theorem demand_descends_to_realized_fibers {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q)
    (constantOnFibers : ∀ a b, pi a = pi b → need a = need b) :
    ∃ decode : RealizedReportFiber pi → Q,
      ∀ a, decode (Quotient.mk (ReportKernel pi) a) = need a := by
  refine ⟨Quotient.lift need ?_, ?_⟩
  · intro a b hab
    exact constantOnFibers a b hab
  · intro a
    rfl

/-- A demand decodes from the realized-report quotient iff it is constant on report fibers.
Note: this theorem uses `Quot.sound` and produces a map from `RealizedReportFiber pi`,
not from the full codomain `R` (`Factors pi need`). See `factors_of_fiber_constant_of_section`
and `factors_of_fiber_constant_of_decidable_image` for the extra hypotheses required to
extend to `Factors pi need` (and `empty_source_no_factors` for why they cannot be dropped). -/
theorem realized_fiber_decode_iff {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) :
    (∃ decode : RealizedReportFiber pi → Q,
      ∀ a, decode (Quotient.mk (ReportKernel pi) a) = need a) ↔
    (∀ a b, pi a = pi b → need a = need b) := by
  constructor
  · rintro ⟨decode, hd⟩ a b hab
    calc
      need a = decode (Quotient.mk (ReportKernel pi) a) := (hd a).symm
      _ = decode (Quotient.mk (ReportKernel pi) b) :=
        congrArg decode (Quotient.sound hab)
      _ = need b := hd b
  · exact demand_descends_to_realized_fibers pi need

/-- Constructive bridge from `¬ O` to fiber-constancy requires `DecidableEq Q`. -/
theorem fiber_constant_of_no_O_decidable {X : Type u} {R : Type v} {Q : Type w}
    [DecidableEq Q] (pi : Report X R) (need : Demand X Q)
    (hno : ∀ a b, ¬ O pi need a b) : ∀ a b, pi a = pi b → need a = need b := by
  intro a b hab
  by_cases hq : need a = need b
  · exact hq
  · exact False.elim (hno a b ⟨hab, hq⟩)

/-- Extension from fiber-constancy to `Factors` when `pi` has a supplied section `R → X`. -/
theorem factors_of_fiber_constant_of_section {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q)
    (sec : R → X) (hsec : ∀ r, pi (sec r) = r)
    (hconst : ∀ a b, pi a = pi b → need a = need b) :
    Factors pi need :=
  ⟨fun r => need (sec r), fun a => hconst (sec (pi a)) a (hsec (pi a))⟩

/-- Extension from fiber-constancy to `Factors` given a default answer `q0 : Q`
and a constructive preimage selector on the realized image of `pi`. -/
theorem factors_of_fiber_constant_of_decidable_image {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) (q0 : Q)
    (choose : (r : R) → Option { x : X // pi x = r })
    (hcomplete : ∀ a, ∃ x, choose (pi a) = some x)
    (hconst : ∀ a b, pi a = pi b → need a = need b) :
    Factors pi need := by
  refine ⟨fun r => match choose r with | some x => need x.val | none => q0, fun a => ?_⟩
  obtain ⟨x, hx⟩ := hcomplete a
  dsimp only
  rw [hx]
  exact hconst x.val a x.property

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
    Aleph.EmptyCarrier.no_report_in_empty_expr ⟨d⟩

#print axioms O_iff_equality_criterion
#print axioms criterionO_blocks_factors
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
#print axioms demand_descends_to_realized_fibers
#print axioms realized_fiber_decode_iff
#print axioms fiber_constant_of_no_O_decidable
#print axioms factors_of_fiber_constant_of_section
#print axioms factors_of_fiber_constant_of_decidable_image


/-- Bridge: MinusOne's kernel obstruction and the functional obstruction
are the same predicate (definitionally, across arbitrary universes). -/
theorem kernelO_iff_obstructionO {X : Type u} {R : Type v} {Q : Type w}
    (q : X → R) (need : X → Q) (a b : X) :
    Aleph.MinusOne.KernelO q need a b ↔ O q need a b :=
  Iff.rfl

#print axioms kernelO_iff_obstructionO

end Aleph.Obstruction

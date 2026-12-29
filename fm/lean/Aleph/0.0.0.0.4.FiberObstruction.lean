import Aleph.«0.0.0.0.3.MarkReports»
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

Terms: `pi` and `need` are supplied.
-/

set_option autoImplicit false

namespace Aleph.Obstruction

universe u v w x y

open Aleph.Report

/-- Equal report and unequal demand at a supplied pair. -/
abbrev O {X : Type u} {R : Type v} {Q : Type w} (pi : Report X R) (need : Demand X Q) (a b : X) : Prop :=
  MinusOne.KernelO pi need a b

/-- A pair agrees under the supplied report relation and fails the supplied need relation. -/
abbrev RelWitness {X : Type u} {R : Type v} {Q : Type w}
    (rr : Relation.On R) (rq : Relation.On Q) (pi : Report X R) (need : Demand X Q) :
    Relation.On X := fun a b => rr (pi a) (pi b) ∧ ¬ rq (need a) (need b)

abbrev CriterionO {X : Type u} {R : Type v} {A : Type w} {Q : Type x}
    (compare : X → X → R) (judge : A → R → Prop) (criterion : A)
    (need : Demand X Q) (a b : X) : Prop :=
  RelWitness (Relation.SameAt compare judge criterion) Eq id need a b

theorem O_iff_equality_criterion {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) (a b : X) :
    O pi need a b ↔ CriterionO (fun x y => (pi x, pi y))
      (fun (_ : Unit) (pair : R × R) => pair.1 = pair.2) () need a b := by
  rfl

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

/-- Re-reading a report preserves a witness when the report relation is preserved. -/
theorem relWitness_postprocess {X : Type u} {R : Type v} {Q : Type w} {S : Type x}
    {rr : Relation.On R} {rs : Relation.On S} {rq : Relation.On Q}
    {pi : Report X R} {need : Demand X Q} {a b : X} (encode : R → S)
    (preserves : ∀ r s, rr r s → rs (encode r) (encode s))
    (h : RelWitness rr rq pi need a b) : RelWitness rs rq (encode ∘ pi) need a b :=
  ⟨preserves _ _ h.1, h.2⟩

theorem O_postprocess {X : Type u} {R : Type v} {Q : Type w} {S : Type x}
    {pi : Report X R} {need : Demand X Q} {a b : X} (encode : R → S)
    (h : O pi need a b) : O (encode ∘ pi) need a b :=
  relWitness_postprocess (rr := Eq) (rs := Eq) (rq := Eq) encode
    (fun _ _ eq => congrArg encode eq) h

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

/-- A decoder on realized fibers extends to all reports when supplied
with a lift from every report to a fiber lying over it. -/
theorem factors_of_fiber_decoder {X : Type u} {R : Type v} {Q : Type w}
    {pi : Report X R} {need : Demand X Q}
    (decode : RealizedReportFiber pi → Q)
    (agrees : ∀ a, decode (Quotient.mk (ReportKernel pi) a) = need a)
    (lift : R → RealizedReportFiber pi)
    (on_image : ∀ a, lift (pi a) = Quotient.mk (ReportKernel pi) a) :
    Factors pi need :=
  ⟨fun r => decode (lift r), fun a => (congrArg decode (on_image a)).trans (agrees a)⟩

/-- Split surjectivity supplies a total decoder from the report-fiber law. -/
theorem factors_of_fiber_law_with_section {X : Type u} {R : Type v} {Q : Type w}
    {pi : Report X R} {need : Demand X Q}
    (sectionMap : R → X) (section_right : ∀ r, pi (sectionMap r) = r)
    (law : ∀ a b, pi a = pi b → need a = need b) :
    Factors pi need :=
  ⟨fun r => need (sectionMap r), fun a => law (sectionMap (pi a)) a (section_right (pi a))⟩

/-- A lookup can select a source on the image and supply an answer only off the image. -/
theorem factors_of_fiber_law_with_lookup {X : Type u} {R : Type v} {Q : Type w}
    {pi : Report X R} {need : Demand X Q}
    (lookup : ∀ r : R, {a : X // pi a = r} ⊕' (∀ a, pi a ≠ r))
    (fallback : ∀ r : R, (∀ a, pi a ≠ r) → Q)
    (law : ∀ a b, pi a = pi b → need a = need b) : Factors pi need := by
  refine ⟨fun r => match lookup r with
    | .inl source => need source.val
    | .inr absent => fallback r absent, ?_⟩
  intro a
  dsimp only
  split
  · rename_i source _
    exact law source.val a source.property
  · rename_i absent _
    exact False.elim (absent a rfl)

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
#print axioms factors_of_fiber_decoder
#print axioms factors_of_fiber_law_with_section
#print axioms factors_of_fiber_law_with_lookup
#print axioms O_blocks_factors
#print axioms O_postprocess
#print axioms relWitness_irrefl
#print axioms relWitness_symm
#print axioms relWitness_blocks_decoder
#print axioms relWitness_eq_iff
#print axioms relWitness_postprocess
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

/-- Two functions agree on equal reports. -/
abbrev FiberConstant {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) : Prop :=
  ∀ a b, pi a = pi b → need a = need b

/-- A demand recovers from the realized report quotient (no inhabitedness premise). -/
abbrev Recoverable {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) : Prop :=
  ∃ decode : RealizedReportFiber pi → Q,
    ∀ a, decode (Quotient.mk (ReportKernel pi) a) = need a

/-- Alias of `RealizedReportFiber` (matching the quotient-image terminology of `0.2.3.1.*`). -/
abbrev Image {X : Type u} {R : Type v} (pi : Report X R) := RealizedReportFiber pi

/-- Canonical projection onto `Image pi`. -/
abbrev compress {X : Type u} {R : Type v} (pi : Report X R) (x : X) : Image pi :=
  Quotient.mk (ReportKernel pi) x

/-- Recoverability on realized report fibers is equivalent to fiber constancy. -/
theorem recoverable_iff_fiberConstant {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) :
    Recoverable pi need ↔ FiberConstant pi need :=
  realized_fiber_decode_iff pi need

/-- Compatibility alias for `recoverable_iff_fiberConstant`. -/
theorem recoverable_iff_fiber_constant {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) :
    Recoverable pi need ↔ FiberConstant pi need :=
  recoverable_iff_fiberConstant pi need

/-- Kernel pair of a report `pi : X → R`, i.e. the pullback `X ×_R X`. -/
abbrev KernelPair {X : Type u} {R : Type v} (pi : Report X R) :=
  { p : X × X // pi p.1 = pi p.2 }

/-- Uniqueness of any decoder factoring a demand through `RealizedReportFiber pi`. -/
theorem realized_fiber_decode_unique {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q)
    {d₁ d₂ : RealizedReportFiber pi → Q}
    (h₁ : ∀ a, d₁ (Quotient.mk (ReportKernel pi) a) = need a)
    (h₂ : ∀ a, d₂ (Quotient.mk (ReportKernel pi) a) = need a) : d₁ = d₂ :=
  funext fun q => Quotient.inductionOn q fun a => (h₁ a).trans (h₂ a).symm

/-- Universal property: `RealizedReportFiber pi` is the coequalizer of the
two projections `fst, snd : KernelPair pi → X`. -/
theorem realizedReportFiber_isCoequalizer {X : Type u} {R : Type v} {Q : Type w}
    (pi : Report X R) (need : Demand X Q) :
    (∀ e : KernelPair pi, need e.1.1 = need e.1.2) ↔
    ∃ decode : RealizedReportFiber pi → Q,
      (∀ a, decode (Quotient.mk (ReportKernel pi) a) = need a) ∧
      ∀ decode', (∀ a, decode' (Quotient.mk (ReportKernel pi) a) = need a) →
        decode' = decode := by
  constructor
  · intro h
    obtain ⟨decode, hdec⟩ := demand_descends_to_realized_fibers pi need
      (fun a b hab => h ⟨(a, b), hab⟩)
    exact ⟨decode, hdec, fun decode' hdec' => realized_fiber_decode_unique pi need hdec' hdec⟩
  · rintro ⟨decode, hdec, _⟩ ⟨⟨a, b⟩, hab⟩
    exact (realized_fiber_decode_iff pi need).mp ⟨decode, hdec⟩ a b hab

/-- Canonical surjection (epimorphism) onto `RealizedReportFiber pi`. -/
def realizedProjection {X : Type u} {R : Type v} (pi : Report X R) (x : X) :
    RealizedReportFiber pi :=
  Quotient.mk (ReportKernel pi) x

/-- Canonical injection (monomorphism) from `RealizedReportFiber pi` into `R`. -/
def realizedInclusion {X : Type u} {R : Type v} (pi : Report X R) :
    RealizedReportFiber pi → R :=
  Quotient.lift pi (fun _ _ h => h)

/-- Canonical epi–mono image factorization `pi = realizedInclusion pi ∘ realizedProjection pi`. -/
theorem realized_epi_mono_factorization {X : Type u} {R : Type v} (pi : Report X R) :
    (∀ x, realizedInclusion pi (realizedProjection pi x) = pi x) ∧
    Function.Surjective (realizedProjection pi) ∧
    Function.Injective (realizedInclusion pi) := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro q
    exact Quotient.inductionOn q fun x => ⟨x, rfl⟩
  · intro q₁ q₂ heq
    refine Quotient.inductionOn₂ q₁ q₂ (fun a b hab => ?_) heq
    exact Quotient.sound hab

#print axioms recoverable_iff_fiberConstant
#print axioms recoverable_iff_fiber_constant
#print axioms realized_fiber_decode_unique
#print axioms realizedReportFiber_isCoequalizer
#print axioms realized_epi_mono_factorization


/-- Bridge: MinusOne's kernel obstruction and the functional obstruction
are the same predicate (definitionally). -/
theorem kernelO_iff_obstructionO {X : Type u} {R : Type v} {Q : Type w}
    (q : X → R) (need : X → Q) (a b : X) :
    Aleph.MinusOne.KernelO q need a b ↔ O q need a b :=
  Iff.rfl

#print axioms kernelO_iff_obstructionO

end Aleph.Obstruction

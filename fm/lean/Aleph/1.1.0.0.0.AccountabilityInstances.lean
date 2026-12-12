import Aleph.«1.1.0.0.141.ProposalAdmissionBridge»
import Aleph.«1.1.0.0.21.EvaluatorGluingDefect»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/AccountabilityInstances.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Accountability instances of the fibre criterion: three kinds of local green and global red, the justified no-change, context change, and closing an obligation without establishing it

Source: an audit of 2026-11-14 over this repository at 53b5e882, the Local Green Global Red
repository (LGGR) at 5a132051a6, the Cognitive Warfare repository (CW) at bcf8b48f55,
Anomalon at f0b062a027, the Proposal Fidelity Protocol repository (PFP) at 149ce3a54e, the
finite quantum mechanics repository at cc3e68a9c5 and Genesis (19L57G1) at 217130a61a. The
statements are new. They are instances of results this repository already holds and import
them: `FiberConstant`, `FactorsOnImage` and `equal_report_opposite_decision_no_decoder`
(TFQ-0626), and `dl` (DER-162). Nothing is copied from a legacy file.

Layer: formal distinctions over declared abstract or finite models. None is an operational
specification, none is a performed witnessing, and none says anything about the code of any
engine, about any institution, or about whether a real plant, agent or record is inside the
model.

Content.

Local green and global red is three different situations, told apart by the fibre of the
all-green report (`report E`, everything the local evaluators say).
* Wrong rule, nothing lost: if the global verdict is constant on report classes, one red
  all-green presentation makes every all-green presentation red (`lggr_all_green_red`).
  Fixture: two units each pass, the global rule forbids both at once (`kind_a_fixture`).
* Information lost: one red and one green all-green presentation refute every decoder of
  the global verdict from the reports (`lggr_mixed_green_no_decoder`). Fixture: a coordinate
  the local evaluators never read (`kind_b_fixture`).
* No presentation at all for the report: not restated here; DER-15
  (`twisted_triangle_pairwise_solvable_no_global`) and `empty_fiber_condition_vacuous` of
  DER-117 hold it.
For two evaluators a witness has the evaluator defect -1 of DER-162
(`lggr_two_evaluators_defect`). The index type of local evaluators is arbitrary.

The justified no-change. A response is an action or a request for more observation
(`Resp`). `Correct` says: an answered action is the correct one at every presentation with
that report, and a request is made only where two presentations with that report need
different actions. No action is singled out: "no change" is one value of the correct
action, and the statements hold for every value. Then a correct responder answers the
correct action on every report class where it is constant (`correct_answers_on_constant`),
requests on every class where it is not (`correct_asks_on_mixed`), so it is determined on
occupied reports (`correct_unique`). A responder that answers a fixed action on a report
shared with a presentation needing another is not correct (`silent_answer_refuted`); a
responder that requests on a class with one correct action is not correct
(`reflexive_ask_refuted`). The four cases are decided on one fixture (`spt_fixture_*`).

Context change. Constancy on report classes survives admitting fewer presentations
(`fiberConstant_restrict`) and a finer report (`fiberConstant_refine`), and can fail under
more presentations (`enlarge_breaks`) or a coarser report (`coarsen_breaks`).

Obligations. `Resolution` has five states. Only `discharged` establishes; `waived`,
`superseded` and `refused` are exactly the states that are closed and establish nothing
(`closed_not_establishes`). Under a supplied certification rule (`CertRule`: a certified
node has its own obligation discharged and certified dependencies), anything upstream that
is not discharged blocks certification downstream along any dependency path
(`no_promotion`). If two ledgers with different established sets have one summary, no
decoder of the summary recovers whether an obligation is established (`handoff_no_decoder`).

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* Presentations, reports, verdicts, correct actions and ledgers are supplied functions.
* `CertRule` is a hypothesis of `no_promotion`: the theorem states what the rule implies,
  not that any system obeys the rule.
* Fixtures are stipulated Boolean tables.

Not claimed: that any deployed system satisfies `Correct` or `CertRule`; any statement
about authority, roles or identity (TFQ-0684 and DER-189 hold the split-fibre statement for
authorization; role identity is not formalised); anything about time, stale readings,
dependent sensors with rates, or whether the admitted presentations contain the actual
situation. Those are OWE-121.
-/
namespace WitnessedDifference.AccountabilityInstances

open WitnessedDifference.ProposalAdmissionBridge

universe u v w z

/-! ## Local green and global red -/

/-- Every local evaluator passes at `p`. -/
def AllGreen {P : Type u} {ι : Type v} (E : ι → P → Bool) (p : P) : Prop :=
  ∀ i, E i p = true

/-- The local report: everything the local evaluators say about `p`. -/
def report {P : Type u} {ι : Type v} (E : ι → P → Bool) (p : P) : ι → Bool :=
  fun i => E i p

/-- A presentation where every local evaluator passes and the global one fails. -/
structure LGGRWitness {P : Type u} {ι : Type v} (E : ι → P → Bool) (Eg : P → Bool) where
  p : P
  green : AllGreen E p
  red : Eg p = false

theorem all_green_same_report {P : Type u} {ι : Type v} (E : ι → P → Bool) (p q : P)
    (hp : AllGreen E p) (hq : AllGreen E q) : report E p = report E q :=
  funext fun i => (hp i).trans (hq i).symm

theorem lggr_mixed_green_no_decoder {P : Type u} {ι : Type v} (E : ι → P → Bool)
    (Eg : P → Bool) (w : LGGRWitness E Eg) (q : P) (green : AllGreen E q)
    (ok : Eg q = true) : ¬ FactorsOnImage (report E) Eg := by
  apply equal_report_opposite_decision_no_decoder (report E) Eg w.p q
    (all_green_same_report E w.p q w.green green)
  rw [w.red, ok]
  exact Bool.noConfusion

theorem lggr_all_green_red {P : Type u} {ι : Type v} (E : ι → P → Bool) (Eg : P → Bool)
    (w : LGGRWitness E Eg) (h : FiberConstant (report E) Eg) (q : P)
    (green : AllGreen E q) : Eg q = false := by
  rw [← w.red]
  exact h q w.p (all_green_same_report E q w.p green w.green)

theorem lggr_two_evaluators_defect {P : Type u} (E : Bool → P → Bool) (Eg : P → Bool)
    (w : LGGRWitness E Eg) :
    WitnessedDifference.EvaluatorGluingDefect.dl (E true w.p) (E false w.p) (Eg w.p) = -1 := by
  rw [w.green true, w.green false, w.red]
  rfl

/-- Two units; local evaluator `i` reads unit `i`. -/
def unitE (i : Bool) (p : Bool × Bool) : Bool := if i then p.1 else p.2

/-- The global rule of the fixture: not both units at once. -/
def notBoth (p : Bool × Bool) : Bool := !(p.1 && p.2)

theorem kind_a_fixture :
    Nonempty (LGGRWitness unitE notBoth) ∧ FiberConstant (report unitE) notBoth := by
  refine ⟨⟨⟨(true, true), fun i => by cases i <;> rfl, rfl⟩⟩, ?_⟩
  intro x y h
  have h1 : x.1 = y.1 := congrFun h true
  have h2 : x.2 = y.2 := congrFun h false
  show (!(x.1 && x.2)) = !(y.1 && y.2)
  rw [h1, h2]

/-- Local evaluator `i` reads coordinate `i` of the first two; the third is never read. -/
def hiddenE (i : Bool) (p : Bool × Bool × Bool) : Bool := if i then p.1 else p.2.1

/-- The global verdict of the fixture needs all three coordinates. -/
def allThree (p : Bool × Bool × Bool) : Bool := p.1 && p.2.1 && p.2.2

theorem kind_b_fixture : ¬ FactorsOnImage (report hiddenE) allThree :=
  lggr_mixed_green_no_decoder hiddenE allThree
    ⟨(true, true, false), fun i => by cases i <;> rfl, rfl⟩
    (true, true, true) (fun i => by cases i <;> rfl) rfl

/-! ## The justified no-change -/

/-- A response: an action, or a request for more observation. -/
inductive Resp (Act : Type w) where
  | act : Act → Resp Act
  | ask : Resp Act

/-- A responder reading only the report is correct when every answered action is the correct
one at each presentation with that report, and a request is made only where two
presentations with that report need different actions. -/
def Correct {P : Type u} {D : Type v} {Act : Type w} (Q : P → D) (f : P → Act)
    (rho : D → Resp Act) : Prop :=
  ∀ p, (∀ a, rho (Q p) = Resp.act a → a = f p) ∧
       (rho (Q p) = Resp.ask → ∃ q, Q q = Q p ∧ f q ≠ f p)

theorem responder_iff_fiberConstant {P : Type u} {D : Type v} {Act : Type w}
    (Q : P → D) (f : P → Act) :
    (∀ p0, ∃ a, ∀ p, Q p = Q p0 → a = f p) ↔ FiberConstant Q f := by
  constructor
  · intro h x y hxy
    obtain ⟨a, ha⟩ := h y
    rw [← ha x hxy, ← ha y rfl]
  · intro h p0
    exact ⟨f p0, fun p hp => (h p p0 hp).symm⟩

theorem correct_asks_on_mixed {P : Type u} {D : Type v} {Act : Type w}
    (Q : P → D) (f : P → Act) (rho : D → Resp Act) (hc : Correct Q f rho)
    (p q : P) (same : Q q = Q p) (differ : f q ≠ f p) : rho (Q p) = Resp.ask := by
  cases hr : rho (Q p) with
  | ask => rfl
  | act a =>
    have h1 : a = f p := (hc p).1 a hr
    have h2 : a = f q := (hc q).1 a (by rw [same]; exact hr)
    exact absurd (h2.symm.trans h1) differ

theorem correct_answers_on_constant {P : Type u} {D : Type v} {Act : Type w}
    (Q : P → D) (f : P → Act) (rho : D → Resp Act) (hc : Correct Q f rho)
    (p : P) (constant : ∀ q, Q q = Q p → f q = f p) : rho (Q p) = Resp.act (f p) := by
  cases hr : rho (Q p) with
  | ask =>
    obtain ⟨q, hq, hne⟩ := (hc p).2 hr
    exact absurd (constant q hq) hne
  | act a => rw [(hc p).1 a hr]

theorem correct_unique {P : Type u} {D : Type v} {Act : Type w}
    (Q : P → D) (f : P → Act) (rho sigma : D → Resp Act)
    (h1 : Correct Q f rho) (h2 : Correct Q f sigma) (p : P) : rho (Q p) = sigma (Q p) := by
  cases hr : rho (Q p) with
  | ask =>
    obtain ⟨q, hq, hne⟩ := (h1 p).2 hr
    exact (correct_asks_on_mixed Q f sigma h2 p q hq hne).symm
  | act a =>
    cases hs : sigma (Q p) with
    | ask =>
      obtain ⟨q, hq, hne⟩ := (h2 p).2 hs
      have := correct_asks_on_mixed Q f rho h1 p q hq hne
      rw [hr] at this
      exact nomatch this
    | act b => rw [(h1 p).1 a hr, (h2 p).1 b hs]

theorem silent_answer_refuted {P : Type u} {D : Type v} {Act : Type w}
    (Q : P → D) (f : P → Act) (rho : D → Resp Act) (quiet : Act)
    (p q : P) (same : Q q = Q p) (answered : rho (Q p) = Resp.act quiet)
    (needs : f q ≠ quiet) : ¬ Correct Q f rho := by
  intro hc
  exact needs ((hc q).1 quiet (by rw [same]; exact answered)).symm

theorem reflexive_ask_refuted {P : Type u} {D : Type v} {Act : Type w}
    (Q : P → D) (f : P → Act) (rho : D → Resp Act)
    (p : P) (constant : ∀ q, Q q = Q p → f q = f p) (asked : rho (Q p) = Resp.ask) :
    ¬ Correct Q f rho := by
  intro hc
  obtain ⟨q, hq, hne⟩ := (hc p).2 asked
  exact hne (constant q hq)

theorem unsafe_of_fibre_veto {P : Type u} {D : Type v} {Act : Type w}
    (Q : P → D) (allowed : P → Act → Prop) (pi : D → Act) (p q : P)
    (same : Q p = Q q) (veto : ¬ allowed q (pi (Q p))) : ¬ ∀ x, allowed x (pi (Q x)) :=
  fun h => veto (same ▸ h q)

/-- Fixture actions: leave as is, or change. -/
inductive Move where
  | keep
  | change
  deriving DecidableEq

/-- Fixture presentations: (lamp, hidden). The lamp is read; `hidden` is not. -/
def lamp (p : Bool × Bool) : Bool := p.1

/-- Correct action of the fixture: with the lamp on, keep exactly when `hidden` is on;
with the lamp off, change. -/
def needed (p : Bool × Bool) : Move :=
  if p.1 then (if p.2 then Move.keep else Move.change) else Move.change

theorem spt_fixture_lamp_off_constant :
    ∀ q : Bool × Bool, lamp q = lamp (false, true) → needed q = needed (false, true) := by
  intro q h
  have h1 : q.1 = false := h
  show (if q.1 then (if q.2 then Move.keep else Move.change) else Move.change) = Move.change
  rw [h1]
  rfl

theorem spt_fixture_keep_on_off_refuted (rho : Bool → Resp Move)
    (answered : rho false = Resp.act Move.keep) : ¬ Correct lamp needed rho :=
  silent_answer_refuted lamp needed rho Move.keep (false, true) (false, true) rfl answered
    (by decide)

theorem spt_fixture_ask_on_off_refuted (rho : Bool → Resp Move)
    (asked : rho false = Resp.ask) : ¬ Correct lamp needed rho :=
  reflexive_ask_refuted lamp needed rho (false, true) spt_fixture_lamp_off_constant asked

theorem spt_fixture_lamp_on_must_ask (rho : Bool → Resp Move)
    (hc : Correct lamp needed rho) : rho true = Resp.ask :=
  correct_asks_on_mixed lamp needed rho hc (true, true) (true, false) rfl (by decide)

theorem spt_fixture_correct_responder_exists :
    Correct lamp needed (fun d => if d then Resp.ask else Resp.act Move.change) := by
  intro p
  obtain ⟨a, b⟩ := p
  cases a <;> cases b
  · exact ⟨fun x h => (Resp.act.inj h).symm, (fun h => nomatch h)⟩
  · exact ⟨fun x h => (Resp.act.inj h).symm, (fun h => nomatch h)⟩
  · exact ⟨(fun _ h => nomatch h), fun _ => ⟨(true, true), rfl, by decide⟩⟩
  · exact ⟨(fun _ h => nomatch h), fun _ => ⟨(true, false), rfl, by decide⟩⟩

/-! ## Context change -/

theorem fiberConstant_restrict {P : Type u} {D : Type v} {Y : Type w}
    (Q : P → D) (r : P → Y) (S : P → Prop) (h : FiberConstant Q r) :
    FiberConstant (fun s : {p // S p} => Q s.1) (fun s => r s.1) :=
  fun s t hs => h s.1 t.1 hs

theorem fiberConstant_refine {P : Type u} {D : Type v} {D' : Type z} {Y : Type w}
    (Q : P → D) (Q' : P → D') (r : P → Y) (c : D' → D) (hc : ∀ p, c (Q' p) = Q p)
    (h : FiberConstant Q r) : FiberConstant Q' r := by
  intro x y hxy
  apply h
  rw [← hc x, ← hc y, hxy]

theorem enlarge_breaks :
    FiberConstant (fun _ : {b : Bool // b = true} => ()) (fun s => s.1) ∧
    ¬ FiberConstant (fun _ : Bool => ()) (fun b : Bool => b) := by
  refine ⟨fun s t _ => s.2.trans t.2.symm, fun h => ?_⟩
  exact Bool.noConfusion (h true false rfl)

theorem coarsen_breaks :
    FiberConstant (fun b : Bool => b) (fun b : Bool => b) ∧
    ¬ FiberConstant (fun _ : Bool => ()) (fun b : Bool => b) :=
  ⟨fun _ _ h => h, fun h => Bool.noConfusion (h true false rfl)⟩

/-! ## Obligations -/

/-- How an obligation stands. -/
inductive Resolution where
  | outstanding
  | discharged
  | waived
  | superseded
  | refused
  deriving DecidableEq

/-- Only a discharge establishes what was owed. -/
def establishes : Resolution → Bool
  | Resolution.discharged => true
  | _ => false

/-- An obligation is closed in every state but `outstanding`. -/
def closed : Resolution → Bool
  | Resolution.outstanding => false
  | _ => true

theorem establishes_closed (r : Resolution) (h : establishes r = true) : closed r = true := by
  cases r <;> first | rfl | exact Bool.noConfusion h

theorem closed_not_establishes (r : Resolution) :
    (closed r = true ∧ establishes r = false) ↔
      (r = Resolution.waived ∨ r = Resolution.superseded ∨ r = Resolution.refused) := by
  cases r <;> decide

/-- A certification rule over a dependency relation: a certified node has its own obligation
discharged, and every node it depends on is certified. -/
structure CertRule {N : Type u} (dep : N → N → Prop) (own : N → Resolution)
    (cert : N → Prop) : Prop where
  own_discharged : ∀ n, cert n → establishes (own n) = true
  deps_certified : ∀ n d, cert n → dep n d → cert d

/-- `Reaches dep n m`: `m` is `n` or is reached from `n` along dependencies. -/
inductive Reaches {N : Type u} (dep : N → N → Prop) : N → N → Prop where
  | refl (n : N) : Reaches dep n n
  | step {a b c : N} : dep a b → Reaches dep b c → Reaches dep a c

theorem no_promotion {N : Type u} (dep : N → N → Prop) (own : N → Resolution)
    (cert : N → Prop) (R : CertRule dep own cert) (n m : N) (path : Reaches dep n m)
    (owed : establishes (own m) = false) : ¬ cert n := by
  intro hc
  induction path with
  | refl k => exact Bool.noConfusion ((R.own_discharged k hc).symm.trans owed)
  | step hab _ ih => exact ih owed (R.deps_certified _ _ hc hab)

theorem waiver_blocks_certification {N : Type u} (dep : N → N → Prop) (own : N → Resolution)
    (cert : N → Prop) (R : CertRule dep own cert) (n m : N) (path : Reaches dep n m)
    (waived : own m = Resolution.waived) : ¬ cert n :=
  no_promotion dep own cert R n m path (by rw [waived]; rfl)

theorem handoff_no_decoder {N : Type u} {D : Type v} (summary : (N → Resolution) → D)
    (L L' : N → Resolution) (same : summary L = summary L') (n : N)
    (differ : establishes (L n) ≠ establishes (L' n)) :
    ¬ FactorsOnImage summary (fun K : N → Resolution => establishes (K n)) :=
  equal_report_opposite_decision_no_decoder summary _ L L' same differ

end WitnessedDifference.AccountabilityInstances

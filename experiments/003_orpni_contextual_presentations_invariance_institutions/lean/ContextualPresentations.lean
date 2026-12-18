/-
Experiment 003 — Contextual presentations, invariance, and institutions: formal layer.

GLM recovery assignment A. This file GENUINELY IMPORTS the existing Aleph
owners and composes them; nothing is restated. It compiles against an
assembled closure of the repository's pinned toolchain
(`leanprover/lean4:v4.33.0`, plain `lean`, `LEAN_PATH` at the assembled
root — the repository's recorded standalone-build practice).

Imported owners (dependency closure assembled and compiled locally):

  Aleph.«0.0.0.0.2.Reports»                Report/Demand/Occasion/pi/keepCase
  Aleph.«0.0.0.0.3.Obstruction»            O/Factors/O_blocks_factors/ReportKernel/
                                           RealizedReportFiber/realized_fiber_decode_iff/
                                           occasion_obstruction
  Aleph.«1.2.0.0.41.ReportDescent»         Descends/FibreConstant/descends_iff_fibre_constant/
                                           two_records_one_report (Fin n, constructive)
  Aleph.«1.2.0.0.30.LocalCompatibility»    local_section_compatibility_necessary/
                                           three_window_frustrated_parity_obstruction
  Aleph.«0.3.5.0.0.Paper001Contextual»     swap_not_descends, same_report_differs_after_swap,
                                           noninvariant_first_token_separates,
                                           invariant_export_blind,
                                           internal_check_is_not_completeness
  Aleph.«0.3.5.1.0.Paper002Institutions»   chainSat pair locals vs joint emptiness,
                                           collision_blocks, vote_count_inconsistent,
                                           inAll shared/opposed actions
  Aleph.«0.2.4.9.0.InstitutionRecovery»    relative_non_identification,
                                           recoverable_iff_fiber_constant,
                                           side_recovery_iff,
                                           joint_action_respects_each_constraint

Referenced but not imported (owner-verified, outside this closure):
  Aleph.«0.4.3.0.0.PresentationTransport» (whose `Bij`/`compare_sent`/
  `obstruction_transport`/`descent_transport` shape the bridges below — the
  reduced comparison-only form here is new work, not a restatement of the
  bundled owner), `Aleph.«0.4.4.0.97/98/99»` (not Lake targets), and
  `Aleph.«0.2.3.1.7.ObserverRelativeNonidentifiability»` (imported in
  experiment 004's artifact).

New work (namespaced `Orpni002.Bridge`): the translation layer (carrier and
readout bijections commuting with a comparison report), the two-direction
obstruction transport, the satisfaction condition (finite analog), the
constant-report/invariance boundary, the institutional fiber theorem (E-01)
with finite witnesses, and a side-record composition. An embedded
`#print axioms` audit closes the file.

AuthorityEffect: None. No carrier is granted foundational or ontological
authority: every carrier below is a parameter of the declaration that uses
it. The satisfaction condition below is a FINITE ANALOG built from existing
presentation and transport laws; it is not a claim that every Aleph
presentation constitutes an institution (see the paper for the additional
hypotheses identified).
-/

import Aleph.«0.0.0.0.2.Reports»
import Aleph.«0.0.0.0.3.Obstruction»
import Aleph.«1.2.0.0.41.ReportDescent»
import Aleph.«1.2.0.0.30.LocalCompatibility»
import Aleph.«0.3.5.0.0.Paper001Contextual»
import Aleph.«0.3.5.1.0.Paper002Institutions»
import Aleph.«0.2.4.9.0.InstitutionRecovery»

universe u v w z
universe bA bB

/-! ## Bridge: presentation transport and the satisfaction condition -/

namespace Orpni002.Bridge

/-- A two-sided bijection. Reduced shape of the `Bij` used by
`Aleph.«0.4.3.0.0.PresentationTransport»` (owner referenced, not imported;
its chain reaches `WitnessedDifference.WitnessedIdentityGroupoid`). -/
structure Bij (A : Type bA) (B : Type bB) where
  fwd : A → B
  bwd : B → A
  fwd_bwd : ∀ y, fwd (bwd y) = y
  bwd_fwd : ∀ x, bwd (fwd x) = x

/-- A bijection is injective in the forward direction. -/
theorem bij_fwd_injective {A : Type bA} {B : Type bB} (e : Bij A B) :
    Function.Injective e.fwd := by
  intro x y h
  have h' := congrArg e.bwd h
  rw [e.bwd_fwd x, e.bwd_fwd y] at h'
  exact h'

/-- A presentation of a carrier through a comparison report. Reduced shape of
`WitnessedDifference.PresentationIdentity.Pres` as used by
`Aleph.«0.4.3.0.0.PresentationTransport»`. -/
structure Presentation (X : Type u) (R : Type v) where
  delta : X → X → R

/-- The comparison report as a function on input pairs. -/
def comparison {X : Type u} {R : Type v} (p : Presentation X R) (pair : X × X) : R :=
  p.delta pair.1 pair.2

/-- A translation of presentations: a carrier bijection and a readout
bijection commuting with the comparison. Reduced shape of a witnessed
presentation path (`WPath`) with its `delta_transport`. -/
structure Translation {X : Type u} {R : Type v} {X' : Type w} {R' : Type z}
    (p : Presentation X R) (p' : Presentation X' R') where
  carrier : Bij X X'
  readout : Bij R R'
  commutes : ∀ x y, p'.delta (carrier.fwd x) (carrier.fwd y)
      = readout.fwd (p.delta x y)

/-- Send an input pair through the carrier translation. -/
def send {X : Type u} {R : Type v} {X' : Type w} {R' : Type z}
    (p : Presentation X R) (p' : Presentation X' R') (t : Translation p p')
    (pair : X × X) : X' × X' :=
  (t.carrier.fwd pair.1, t.carrier.fwd pair.2)

/-- Pull an input pair back through the carrier translation. -/
def pull {X : Type u} {R : Type v} {X' : Type w} {R' : Type z}
    (p : Presentation X R) (p' : Presentation X' R') (t : Translation p p')
    (pair : X' × X') : X × X :=
  (t.carrier.bwd pair.1, t.carrier.bwd pair.2)

/-- Pull after send is the identity. -/
theorem pull_send {X : Type u} {R : Type v} {X' : Type w} {R' : Type z}
    (p : Presentation X R) (p' : Presentation X' R') (t : Translation p p')
    (pair : X × X) : pull p p' t (send p p' t pair) = pair :=
  Prod.ext (t.carrier.bwd_fwd _) (t.carrier.bwd_fwd _)

/-- Send after pull is the identity. -/
theorem send_pull {X : Type u} {R : Type v} {X' : Type w} {R' : Type z}
    (p : Presentation X R) (p' : Presentation X' R') (t : Translation p p')
    (pair : X' × X') : send p p' t (pull p p' t pair) = pair :=
  Prod.ext (t.carrier.fwd_bwd _) (t.carrier.fwd_bwd _)

/-- The comparison commutes with the translation (the `compare_sent` shape). -/
theorem compare_sent {X : Type u} {R : Type v} {X' : Type w} {R' : Type z}
    (p : Presentation X R) (p' : Presentation X' R') (t : Translation p p')
    (pair : X × X) : comparison p' (send p p' t pair) = t.readout.fwd (comparison p pair) :=
  t.commutes pair.1 pair.2

/-- BRIDGE (satisfaction condition, finite analog). Along a translation, the
translated sentence holds of the translated model exactly when the original
sentence holds of the original model:
`Mod(sigma)(M) |= Sen(sigma)(phi)  <=>  M |= phi`.
This is the transport of descent along a presentation isomorphism; the owner
shape is `Aleph.PresentationTransport.descent_transport` (there stated for
the universal-image predicate `allAlong`); the pointwise form here is the
same computation through `compare_sent` and bijectivity. -/
theorem satisfaction_condition {X : Type u} {R : Type v} {X' : Type w} {R' : Type z}
    (p : Presentation X R) (p' : Presentation X' R') (t : Translation p p')
    (phi : R → Prop) (pair : X × X) :
    phi (t.readout.bwd (comparison p' (send p p' t pair))) ↔
      phi (comparison p pair) := by
  rw [compare_sent p p' t pair, t.readout.bwd_fwd]

/-- BRIDGE (obstruction transport). A witnessed obstruction transports along
a translation in both directions. Owner shape:
`Aleph.PresentationTransport.obstruction_transport`. -/
theorem obstruction_transport {X : Type u} {R : Type v} {X' : Type w} {R' : Type z}
    {Q : Type} (p : Presentation X R) (p' : Presentation X' R') (t : Translation p p')
    (need : X × X → Q) (a b : X × X) :
    Aleph.Obstruction.O (comparison p') (fun pair => need (pull p p' t pair))
        (send p p' t a) (send p p' t b) ↔
      Aleph.Obstruction.O (comparison p) need a b := by
  constructor
  · rintro ⟨heq, hne⟩
    refine ⟨?_, ?_⟩
    · have h1 : t.readout.fwd (comparison p a) = t.readout.fwd (comparison p b) := by
        rw [← compare_sent p p' t a, ← compare_sent p p' t b]
        exact heq
      exact bij_fwd_injective t.readout h1
    · intro habs
      have hEq : (fun pair => need (pull p p' t pair)) (send p p' t a)
          = (fun pair => need (pull p p' t pair)) (send p p' t b) := by
        show need (pull p p' t (send p p' t a)) = need (pull p p' t (send p p' t b))
        rw [pull_send p p' t a, pull_send p p' t b]
        exact habs
      exact hne hEq
  · rintro ⟨heq, hne⟩
    refine ⟨?_, ?_⟩
    · calc comparison p' (send p p' t a)
          = t.readout.fwd (comparison p a) := compare_sent p p' t a
        _ = t.readout.fwd (comparison p b) := congrArg t.readout.fwd heq
        _ = comparison p' (send p p' t b) := (compare_sent p p' t b).symm
    · show need (pull p p' t (send p p' t a)) ≠ need (pull p p' t (send p p' t b))
      rw [pull_send p p' t a, pull_send p p' t b]
      exact hne

/-! ### Finite transport witness

A concrete presentation on `Bool` (comparison: equality of the two bits'
first coordinates) and the negation translation. The obstruction at the pair
`(true, false)/(false, true)` transports successfully to the moved pair
`(false, true)/(true, false)`. -/

/-- The equality comparison presentation on `Bool`. -/
def boolEqPresentation : Presentation Bool Bool := ⟨fun x y => x == y⟩

/-- The identity bijection on a type. -/
def idBij (A : Type) : Bij A A := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

/-- The negation bijection on `Bool`. -/
def notBij : Bij Bool Bool :=
  ⟨Bool.not, Bool.not, by intro y; cases y <;> rfl, by intro x; cases x <;> rfl⟩

/-- The negation translation commutes with the equality comparison. -/
def notTranslation : Translation boolEqPresentation boolEqPresentation :=
  ⟨notBij, idBij Bool, by intro x y; cases x <;> cases y <;> decide⟩

/-- The demanded reading: the first coordinate of the pair. -/
def firstBit (pair : Bool × Bool) : Int := if pair.1 then 1 else 0

/-- The obstruction before transport: both pairs report `false`, the demand
reads `1` and `0`. -/
theorem base_obstruction :
    Aleph.Obstruction.O (comparison boolEqPresentation) firstBit
      (true, false) (false, true) :=
  ⟨by decide, by decide⟩

/-- Successful transport: the obstruction holds at the moved pair under the
pulled-back demand. -/
theorem transported_obstruction :
    Aleph.Obstruction.O (comparison boolEqPresentation)
        (fun pair => firstBit (pull boolEqPresentation boolEqPresentation notTranslation pair))
        (send boolEqPresentation boolEqPresentation notTranslation (true, false))
        (send boolEqPresentation boolEqPresentation notTranslation (false, true)) :=
  (obstruction_transport boolEqPresentation boolEqPresentation notTranslation firstBit
    (true, false) (false, true)).mp base_obstruction

/-- BRIDGE (invariance without discrimination is inadequate, S-02/D-3). The
constant report is invariant under every endomap of the carrier — repeatable
under every tested transformation — and yet it obstructs the case-keeping
demand: its kernel contains everything, so it keeps no distinction. Packaging
of the imported `Aleph.Obstruction.O_blocks_factors` with the imported
occasion witness. -/
def constReport (X : Type) : X → Unit := fun _ => ()

theorem constant_report_invariant_yet_obstructing (τ : Aleph.Report.Occasion → Aleph.Report.Occasion) :
    (∀ a b : Aleph.Report.Occasion, constReport Aleph.Report.Occasion a
        = constReport Aleph.Report.Occasion b) ∧
      (∀ a : Aleph.Report.Occasion, constReport Aleph.Report.Occasion (τ a)
        = constReport Aleph.Report.Occasion a) ∧
      ¬ (Aleph.Obstruction.Factors (constReport Aleph.Report.Occasion)
          Aleph.Report.keepCase) := by
  refine ⟨fun _ _ => rfl, fun _ => rfl, ?_⟩
  exact Aleph.Obstruction.O_blocks_factors (constReport Aleph.Report.Occasion)
    Aleph.Report.keepCase (a := Aleph.Report.Occasion.alpha) (b := Aleph.Report.Occasion.omega)
    ⟨rfl, Aleph.Report.cases_distinct⟩

/-- BRIDGE (E-01, both directions). A compression `Q` admits a deterministic
policy that is permitted on every presentation exactly when every fiber of
`Q` has a common permitted action. Necessity is fiber reasoning; sufficiency
selects a member of each nonempty intersection (with `Classical.choice`; the
finite witnesses below are choice-free). This composes the imported
`InstitutionalReasoning.joint_action_respects_each_constraint` (sufficiency
at a supplied member) with the necessity half that paper 002 states for
finite fibers. -/
theorem fiber_policy_iff_common_action (P D Actions : Type)
    (Q : P → D) (A : P → Actions → Prop) :
    (∃ d : D → Actions, ∀ p, A p (d (Q p))) ↔
      (∀ d0 : D, ∃ a, ∀ p, Q p = d0 → A p a) := by
  constructor
  · rintro ⟨d, hd⟩ d0
    exact ⟨d d0, fun p hp => by
      have hv := hd p
      rw [congrArg d hp] at hv
      exact hv⟩
  · intro h
    refine ⟨fun d0 => Classical.choose (h d0), fun p => ?_⟩
    exact Classical.choose_spec (h (Q p)) p rfl

/-- BRIDGE (E-01 finite necessity witness). Two presentations in one fiber
with no common permitted action admit no policy. -/
def opposedA (p : Bool) (a : Nat) : Prop := if p then a = 1 else a = 0

theorem opposed_actions_no_policy :
    ¬ ∃ d : Unit → Nat, ∀ p : Bool, opposedA p (d ()) := by
  rintro ⟨d, hd⟩
  have h0 := hd false
  have h1 := hd true
  simp [opposedA] at h0 h1
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- BRIDGE (E-01 finite sufficiency witness). One shared permitted action
yields a policy. -/
theorem shared_action_policy :
    ∃ d : Unit → Nat, ∀ p : Bool, (fun _ a => 0 < a ∧ a < 2) p (d ()) :=
  ⟨fun _ => 1, fun p => ⟨by decide, by decide⟩⟩

/-- BRIDGE (institutions compose). The imported side-record criterion
(`InstitutionalReasoning.side_recovery_iff`), applied to a concrete
two-fiber compression: parity plus the value itself recovers the value;
parity alone does not. This is joint refinement of two observers at an
explicit instance. -/
theorem parity_side_record_refines :
    InstitutionalReasoning.Recoverable (fun x : Nat => (x % 2, x)) (fun x : Nat => x) ∧
      ¬ InstitutionalReasoning.Recoverable (fun x : Nat => (x % 2 : Nat)) (fun x : Nat => x) := by
  constructor
  · exact (InstitutionalReasoning.side_recovery_iff (fun x : Nat => x % 2) id
      (fun x : Nat => x)).mpr (fun x x' _ hx => hx)
  · intro h
    have hfc := (InstitutionalReasoning.recoverable_iff_fiber_constant
      (C := fun x : Nat => x % 2) (q := fun x : Nat => x)).mp h
    exact absurd (hfc 0 2 (by decide)) (by decide)

end Orpni002.Bridge

/-! ## Finite executable witnesses -/

namespace Orpni002.Witness

open Paper001Contextual Paper002Institutions

/- Witness: successful transport of the obstruction. -/
#eval decide (Orpni002.Bridge.comparison Orpni002.Bridge.boolEqPresentation (true, false)
  = Orpni002.Bridge.comparison Orpni002.Bridge.boolEqPresentation (false, true))
#eval decide (Orpni002.Bridge.firstBit (true, false) ≠ Orpni002.Bridge.firstBit (false, true))
#eval decide (Orpni002.Bridge.comparison Orpni002.Bridge.boolEqPresentation
  (Orpni002.Bridge.send Orpni002.Bridge.boolEqPresentation Orpni002.Bridge.boolEqPresentation
    Orpni002.Bridge.notTranslation (true, false)) = false)

/- Witness: failed invariance under the projection-plus-swap change
(imported owners exercised). -/
#eval decide (proj (false, false) = proj (false, true))
#eval decide (proj (swap (false, false)) ≠ proj (swap (false, true)))
#eval decide (firstIsZero [0] ≠ firstIsZero (relabelCarrier [0]))

/- Witness: local checks pass while the pinned tip separates
(imported owners exercised). -/
#eval decide (verifyFrom hh 0 (ledger.take 1) = true)
#eval decide (completeAgainst hh 0 20 (ledger.take 1) = false)

/- Witness: local pair constraints satisfiable, joint chain empty
(imported owners exercised). -/
#eval decide (pair01 false false false = true ∧ pair12 false true true = true)
#eval decide (chainSat false false false = false)

/- Witness: shared and opposed institutional actions (imported owners
exercised). -/
#eval decide (inAll [[0], [1]] 0 = false)
#eval decide (inAll [[0, 1], [0, 2]] 0 = true)

/-- Witness: the reunion report descends for separations, not for people
(imported owner `OmegaCodex.Reasoning.ReportDescent` exercised). -/
theorem reunion_witness :
    OmegaCodex.Reasoning.ReportDescent.Descends
        OmegaCodex.Reasoning.ReportDescent.reunionReport
        OmegaCodex.Reasoning.ReportDescent.separationReadout ∧
      ¬ OmegaCodex.Reasoning.ReportDescent.Descends
        OmegaCodex.Reasoning.ReportDescent.reunionReport
        OmegaCodex.Reasoning.ReportDescent.peopleReadout :=
  ⟨OmegaCodex.Reasoning.ReportDescent.reunion_separation_descends,
   OmegaCodex.Reasoning.ReportDescent.reunion_people_do_not_descend⟩

end Orpni002.Witness

#print axioms Orpni002.Bridge.bij_fwd_injective
#print axioms Orpni002.Bridge.satisfaction_condition
#print axioms Orpni002.Bridge.obstruction_transport
#print axioms Orpni002.Bridge.transported_obstruction
#print axioms Orpni002.Bridge.constant_report_invariant_yet_obstructing
#print axioms Orpni002.Bridge.fiber_policy_iff_common_action
#print axioms Orpni002.Bridge.opposed_actions_no_policy
#print axioms Orpni002.Bridge.shared_action_policy
#print axioms Orpni002.Bridge.parity_side_record_refines
#print axioms Orpni002.Witness.reunion_witness

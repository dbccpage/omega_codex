/-
Experiment 003 — Contextual presentations, invariance, and institutions: formal layer.

GLM recovery assignment A. This file imports the canonical Aleph owners and
composes them directly. Duplicate `Bij`, `Presentation`, `Translation`, and
`obstruction_transport` definitions previously in `Orpni002.Bridge` have been
removed in favor of canonical `Aleph.«0.4.3.0.0.PresentationTransport»`.

Imported owners:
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
  Aleph.«0.4.3.0.0.PresentationTransport» comparison/sendPair/pullPair/pull_send/send_pull/
                                           compare_sent/obstruction_transport/descent_transport/
                                           xor_obstruction_moves

New bridge work (namespaced `Orpni002.Bridge`): the pointwise satisfaction
condition (finite analog) stated directly over canonical `WPath` and
`Aleph.PresentationTransport.compare_sent`, the constant-report/invariance
boundary, the institutional fiber theorem (E-01) with finite witnesses, and
a side-record composition. An exhaustive `#print axioms` audit closes the file.

AuthorityEffect: None. No carrier is granted foundational or ontological
authority: every carrier below is a parameter of the declaration that uses
it. The satisfaction condition below is a finite analog built from existing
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
import Aleph.«0.4.3.0.0.PresentationTransport»

/-! ## Bridge: pointwise satisfaction condition over canonical transport -/

namespace Orpni002.Bridge

open WitnessedDifference.PresentationIdentity (Pres)
open WitnessedDifference.WitnessedIdentityGroupoid (WPath xorPres xorNegPath)
open Aleph.PresentationTransport

/-- BRIDGE (satisfaction condition, finite analog). Along a canonical
witnessed presentation path `k : WPath p q`, the pulled-back readout
predicate holds of the translated pair exactly when the original predicate
holds of the original pair. Reuses canonical `Aleph.PresentationTransport.compare_sent`
and `k.res.bwd_fwd` with no shadow `Bij`/`Presentation`/`Translation` types. -/
theorem satisfaction_condition {p q : Pres} (k : WPath p q)
    (phi : p.R → Prop) (pair : p.X × p.X) :
    phi (k.res.bwd (comparison q (sendPair k pair))) ↔
      phi (comparison p pair) := by
  rw [compare_sent k pair, k.res.bwd_fwd]

/-- Finite transport witness delegating directly to canonical
`Aleph.PresentationTransport.xor_obstruction_moves`. -/
theorem xor_transport_witness :
    Aleph.Obstruction.O (comparison xorPres) Prod.fst (true, false) (false, true) ∧
    Aleph.Obstruction.O (comparison xorPres) (fun pair => (pullPair xorNegPath pair).1)
      (sendPair xorNegPath (true, false)) (sendPair xorNegPath (false, true)) :=
  xor_obstruction_moves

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

/- Witness: successful transport of the obstruction (canonical `xorPres`/`xorNegPath`). -/
#eval (show Bool from
    (show Bool from WitnessedDifference.WitnessedIdentityGroupoid.xorPres.obs.delta true false) ==
    (show Bool from WitnessedDifference.WitnessedIdentityGroupoid.xorPres.obs.delta false true))
#eval (show Bool from
    let p := Aleph.PresentationTransport.sendPair
      WitnessedDifference.WitnessedIdentityGroupoid.xorNegPath (true, false)
    WitnessedDifference.WitnessedIdentityGroupoid.xorPres.obs.delta p.1 p.2)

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

#print axioms Orpni002.Bridge.satisfaction_condition
#print axioms Orpni002.Bridge.xor_transport_witness
#print axioms Orpni002.Bridge.constant_report_invariant_yet_obstructing
#print axioms Orpni002.Bridge.fiber_policy_iff_common_action
#print axioms Orpni002.Bridge.opposed_actions_no_policy
#print axioms Orpni002.Bridge.shared_action_policy
#print axioms Orpni002.Bridge.parity_side_record_refines
#print axioms Orpni002.Witness.reunion_witness

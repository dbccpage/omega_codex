---
id: "DER-160"
code: "CW-RECORD-RELATIVE-DETERMINATION-OPERATOR"
title: "Record-Relative Determination Operator: Factivity, Introspection, Refinement and Sound Gates"
stage: "09_information"
spine_rung: 4
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.RecordDetermination"
lean_file: "fm/lean/Math/WitnessedDifference/RecordDetermination.lean"
receipt: "dag/derivations/09_information/evidence/lean_receipts/wdp_record_determination_verification.json"
parents:
  - "OWE-01"
  - "DER-118"
  - "DER-52"
  - "DER-05"
children:
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_record_determination_mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-160: Record-Relative Determination Operator: Factivity, Introspection, Refinement and Sound Gates

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal distinction. A pointwise operator on propositions relative to a supplied record map. It is not an epistemic, institutional or authority claim, not a structural obstruction and not an operational specification.

**Definition.** For a record map `r : X → O`, a proposition `p : X → Prop` and a point `x`:

    Determined r p x  :=  ∀ y, r y = r x → p y.

In words: `p` holds at every point that has the same record as `x`.

**What is derived.**

1. `Determined r p x` is definitionally `allAlong r p (r x)` of DER-118 (`UniversalImageDescent`).
2. It is factive: `Determined r p x → p x`.
3. Positive introspection: `Determined r p x → Determined r (Determined r p) x`.
4. The proposition "has the same record as `x`" is determined at `x`.
5. Refinement. If `s` refines `r` (`s x = s y → r x = r y`), everything determined by `r` is determined by `s`. Conversely, if every proposition determined by `r` is determined by `s`, then `s` refines `r`.
6. Gates. A sound gate on records (`gate (r x) → safe x` for all `x`) gives `gate (r x) → Determined r safe x`. The gate `allAlong r safe` on records is itself sound and lies above every sound gate, in the order of pointwise implication.
7. Determination is constant on record fibres, has a constructive negative introspection, commutes with conjunction, and is monotone in the proposition.
8. Three negative fixtures on `Bool` with the constant record.

**No minimum is claimed.** Item 6 is an order-theoretic greatest-sound-gate statement, not a cost minimum.

## §2. Derivation

Step 1 (bridge). `determined_eq_allAlong`: `Determined r p x = allAlong r p (r x)`.

Step 2 (modal laws). `determined_factive`. `determined_positive_introspection`. `own_record_determined`: `Determined r (fun y => r y = r x) x`. `determined_negative_introspection`: `¬ Determined r p x → Determined r (fun y => ¬ Determined r p y) x`; no excluded middle is used. `determined_fiber_constant`: `r x = r x' → (Determined r p x ↔ Determined r p x')`. `determined_and`: `Determined r (fun y => p y ∧ q y) x ↔ Determined r p x ∧ Determined r q x`. `determined_mono`: from `∀ y, p y → q y`.

Step 3 (refinement). `determined_refinement`: from `hs : ∀ x y, s x = s y → r x = r y`, `Determined r p x → Determined s p x`. `refinement_of_preservation`: from `H : ∀ p x, Determined r p x → Determined s p x`, conclude `∀ x y, s x = s y → r x = r y`.

Step 4 (gates). `gate_sound_determined`: from `hsound : ∀ x, gate (r x) → safe x`, `gate (r x) → Determined r safe x`; it is derived from `allAlong_maximal` of DER-118. `gate_sound_greatest`:

    (∀ x, allAlong r safe (r x) → safe x) ∧ ∀ gate, (∀ x, gate (r x) → safe x) → ∀ y, gate y → allAlong r safe y.

This is the imported `allAlong_greatest_sound` applied to `r` and `safe`, restated in the record vocabulary. Nothing new is derived in it.

Step 5 (negative fixtures). `truth_without_determination`: `isTrue true ∧ ¬ Determined constRec isTrue true`; factivity has no converse. `finer_determines_more`: the identity record refines the constant record and determines `isTrue` at `true`, which the constant record does not; refinement is strict. `unsound_gate_not_determined`: the gate that accepts everything is not sound for `isTrue`, accepts the record of `false`, and `isTrue` is not determined there.

## §3. Lean Correspondence

Module `WitnessedDifference.RecordDetermination` in `fm/lean/Math/WitnessedDifference/RecordDetermination.lean`, receipt `dag/derivations/09_information/evidence/lean_receipts/wdp_record_determination_verification.json`: the receipt records 15 theorems on toolchain `leanprover/lean4:v4.33.0`, axiom tally none: 15. Allowed axioms are `propext` and `Quot.sound`; no `Classical.choice`, no `sorry`, no Mathlib. The receipt was read for this paper; it was not regenerated and no build was run.

All 15 theorems of the receipt are bound to this node.

Main statements (names checked against the Lean source):

- `determined_eq_allAlong`
- `determined_factive`
- `determined_positive_introspection`
- `own_record_determined`
- `determined_refinement`
- `refinement_of_preservation`
- `gate_sound_determined`
- `gate_sound_greatest`
- `determined_fiber_constant`
- `determined_negative_introspection`
- `determined_and`
- `determined_mono`
- `truth_without_determination`
- `finer_determines_more`
- `unsound_gate_not_determined`

## §4. Admissions and Neighbours

Admissions named in the DAG: `S0_lean_core_host` (OWE-01).

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `DER-118` (derives): Imports UniversalImageDescent; Determined r p x is allAlong r p (r x) and the gate statement is derived from allAlong_maximal.
- from `DER-52` (extends_to): Adds the pointwise modal reading (factivity, introspection, refinement) beside the existing fiber statements; not imported.
- from `DER-05` (extends_to): Record-relative pointwise operator beside the existing distinction layer; not imported.

## §5. Source Provenance and Differences from the Source

Recorded in the node and the module header: a core-only reconstruction of the CW repository at revision `15df75f8c153e30a7f5902447fef7e310ed10b2d`, `papers/000_relational_reasoning_and_rsi_impossibility/lean4/EmbeddedLimits.lean` (`Determined`, `determined_is_true`, `positive_introspection`, `own_record_is_determined`, `refinement_preserves_determination`, `fiber_soundness_is_maximal`). The module imports `WitnessedDifference.UniversalImageDescent` (DER-118).

Differences from the source, as recorded: the types are universe-polymorphic; the gate statement is derived from `allAlong_maximal` instead of re-derived; the converse of refinement (`refinement_of_preservation`) is added.

DER-11 (function-level factorization through a finite report decoding iff fibre-constant, which the source registry labels "knows iff determined") is a different statement: it concerns functions, whereas `Determined` here is a pointwise operator on propositions. It is not restated. The edges from DER-52 and DER-05 record neighbouring statements that are not imported.

Named modelling inputs (not Lean axioms): the record map, the propositions and the gate are supplied, not built; no procedure to enumerate a fibre is given or claimed; propositions are `Prop`-valued with no decidability.

## §6. Limits and What Is Not Claimed

- `Determined` is the forall-along-the-record operator evaluated at `r x`. No claim is made that it captures any agent-level notion of knowledge.
- No fibre-enumeration procedure exists here, so nothing is said about how one would check determination.
- `gate_sound_greatest` is an instance of an imported theorem; it adds vocabulary and no content.
- No minimum, bound or cost is stated.
- OPEN/OWED, as recorded: any reading of `Determined` as an agent-level notion; fibre enumeration procedures.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.

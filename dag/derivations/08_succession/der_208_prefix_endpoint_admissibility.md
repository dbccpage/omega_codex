---
id: "DER-208"
code: "WDP-PREFIX-ENDPOINT-ADMISSIBILITY"
title: "Prefix versus Endpoint Admissibility of Int Histories: Breach Persistence, Step and Unsigned-Report Collisions, Checkpoint and Chord-Drop Masking"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "4_LOCAL_GLOBAL_AND_L1_GEOMETRY"
lean_module: "WitnessedDifference.PrefixEndpointAdmissibility"
lean_file: "fm/lean/Math/WitnessedDifference/PrefixEndpointAdmissibility.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_prefix_endpoint_admissibility_verification.json"
parents:
  - "OWE-01"
  - "TFQ-0660"
  - "DER-57"
  - "TFQ-0641"
  - "DER-153"
  - "DER-38"
children: []
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_prefix_endpoint_admissibility_mutations.rs"
ledger_rows:
  - "RT-07"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-208: Prefix versus Endpoint Admissibility of Int Histories: Breach Persistence, Step and Unsigned-Report Collisions, Checkpoint and Chord-Drop Masking

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layer: formal distinction with structural obstruction. No physical or institutional reading.

Carrier: an integer history is a list `H = [x0, x1, .., xn]` of `Int`. For a budget `B`:

- endpoint admissible, `EndpointBounded B H`: `|x_end - x0| <= B`;
- prefix admissible, `PrefixBounded B H`: `|x - x0| <= B` for every visited state `x`;
- steps bounded, `StepsBounded B H`: every consecutive difference has magnitude at most `B`.

The empty history is admissible by convention. `|.|` is `qabs` of `ComponentReports`.

In plain English: checking a path only at its end is weaker than checking it all along, and the
gap shows up in four places.

1. Prefix admissibility implies endpoint admissibility and is the same as endpoint admissibility
   of every prefix. The converse fails (`[0,1,2,1]`, `B = 1`).
2. A prefix breach persists under every extension, so stopping early on one is sound. An endpoint
   breach does not persist (`[0,2]` then `[0,2,1]`).
3. Step bounds give only `|x_end - x0| <= (number of steps) * B`, and budgets add under splicing.
4. Reports. The list of unsigned step sizes does not determine the endpoint verdict; the list of
   signed steps does, for every `B >= 0`. A checkpoint audit on a sublist of positions can miss an
   interior breach. Dropping the chord of a triangle cochain hides non-exactness.

Bound. Task: bound the endpoint drift from per-step bounds. Comparison class: every `Int` history
with all steps of magnitude at most `B`. Cost measure: `|x_end - x0|`. Bound: `(number of steps) * B`,
attained with `B = 1` at every length by the ramp `0, 1, .., n`.

## §2. Derivation

Prefix and endpoint. `endpoint_mem` (the endpoint is a visited state) gives
`prefix_implies_endpoint`. `endpoint_take_mem`, `mem_endpoint_take` (every visited state is the
endpoint of some prefix) give `prefixBounded_iff_every_prefix_endpoint`. Countermodel to the
converse: `endpoint_not_implies_prefix`.

Persistence. `prefix_breach_persists : not (PrefixBounded B H) -> not (PrefixBounded B (H ++ H'))`
(the offending state is still visited and the start is unchanged). `endpoint_breach_not_persistent`.

Steps. `steps_endpoint_bound : StepsBounded B (x0 :: xs) -> qabs (endpoint (x0 :: xs) - x0) <= |xs| * B`
(induction, triangle inequality). `steps_not_endpoint`: `[0,1,2]` has steps bounded by 1 and
drift 2. Attainment: `ramp_steps_endpoint`, `steps_endpoint_bound_attained` (for every `n`, the
ramp has unit steps, `n` steps and drift `n`). Splicing: `endpoint_splice`,
`splice_endpoint_add : EndpointBounded B1 .. -> EndpointBounded B2 .. -> EndpointBounded (B1 + B2) ..`,
and `splice_breach` (`[0,2]` and `[2,4]` each meet `B = 3`; `[0,2,4]` does not).

Reports. `unsigned_report_collision`: `[0,1,0]` and `[0,1,2]` both report `[1,1]` and have
different endpoint verdicts at `B = 1`; `unsigned_report_not_fiber_constant` states this with
`ComponentReports.Collision` and `FiberConstant`. Signed report: `sum_signedSteps` (telescoping:
the signed steps sum to `x_end - x0`), `signed_report_fiber_constant` for `0 <= B`.
`signed_report_negative_budget`: at `B = -1` the histories `[]` and `[0]` have the same signed
report and different verdicts, which is why `0 <= B` is needed under the empty-history convention.

Checkpoints. `stateAt_mem_or_default`, `mem_stateAt`; `prefix_implies_checkpoint` for any index
list; `checkpoint_cover_implies_prefix` when the indices cover every position.
`coarsened_stage_masks_breach`: `[0,1,3,1]` at `B = 2` passes the audit at indices `[1, 3]` and is
not prefix admissible. `regrouping_prefix_scope`: for `[0,2,4,2]` at `B = 2` the audit passes at
`[1,3]`, fails at `[1,2,3]`, and the endpoint is admissible; this is read as a prefix-scope
effect of regrouping.

Triangle cochains. `triExact_iff : TriExact (h01, h12, h02) <-> h01 + h12 = h02` (a potential
exists iff the circulation vanishes). `chainExact_all`: every open chain `(h01, h12)` is exact.
`chord_drop_masks`: `(1,1,1)` is not exact, its chord-drop `(1,1)` is, and `(1,1,2)` is exact with
the same chord-drop. `chord_drop_exactness_collision`, `chord_drop_no_left_inverse`.

## §3. Lean Correspondence

Module `WitnessedDifference.PrefixEndpointAdmissibility` in `fm/lean/Math/WitnessedDifference/PrefixEndpointAdmissibility.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_prefix_endpoint_admissibility_verification.json`: 31 theorems, axiom tally Quot.sound, propext: 9; none: 22. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 31 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`endpoint_mem`, `prefix_implies_endpoint`, `endpoint_not_implies_prefix`, `endpoint_take_mem`, `mem_endpoint_take`, `prefixBounded_iff_every_prefix_endpoint`, `prefix_breach_persists`, `endpoint_breach_not_persistent`, `steps_endpoint_bound`, `steps_not_endpoint`, `ramp_steps_endpoint`, `steps_endpoint_bound_attained`, `endpoint_splice`, `splice_endpoint_add`, `splice_breach`, `unsigned_report_collision`, `unsigned_report_not_fiber_constant`, `sum_signedSteps`, `signed_report_fiber_constant`, `signed_report_negative_budget`, `stateAt_mem_or_default`, `mem_stateAt`, `prefix_implies_checkpoint`, `checkpoint_cover_implies_prefix`, `coarsened_stage_masks_breach`, `regrouping_prefix_scope`, `triExact_iff`, `chainExact_all`, `chord_drop_masks`, `chord_drop_exactness_collision`, `chord_drop_no_left_inverse`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_prefix_endpoint_admissibility_mutations.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`.

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `TFQ-0660` (derives): imports ComponentReports and uses qabs as the absolute value and Collision and FiberConstant for the unsigned-report collision, the signed-report decoding and the chord-drop exactness collision.
- from `DER-57` (extends_to): sits beside the PrefixSafe supply-count criterion of GuardedScheduleTopology; a different predicate (state distance from the start), cited, not imported.
- from `TFQ-0641` (extends_to): prefix admissibility of signed Int histories beside prefix safety of start/finish words; cited, not imported.
- from `DER-153` (extends_to): the two-point fiber minimax and its online monotonicity from the same legacy files are on main in FiberMinimaxAcceptor and are not restated here.
- from `DER-38` (extends_to): retraction_reflects_repair of CochainTransport needs a left inverse; chord_drop_no_left_inverse states that the chord drop has none; cited, not imported.

## §5. Source Provenance and Differences

Recorded in the node: core-only reconstruction of LGGR@0b026fa `lean4/LggrVIII.lean` and
`lean4/LggrVII.lean`, history and report sections. LGGR is not one of the three legacy
repositories listed in the worker brief; the revision is as recorded in the node and was not
re-read here.

Differences recorded in the node: three- and four-state predicates are restated on lists of any
length; the splice deltas are restated as stage histories; the legacy "non-associativity" reading
of the deltas 2, 2, -2 is restated as a prefix-scope effect (the legacy right grouping, whose
inner check `|d2 + d3|` is relative to `x1`, is modelled as the checkpoint audit at indices 1, 3);
the coarsened macro step is generalised to checkpoint audits; collisions are stated with
`ComponentReports.Collision` and `FiberConstant`; exactness of a triangle cochain is stated as
existence of a potential. The content planned for a separate `HistoryAudit` module is merged here.

## §6. Limits and What Is Not Claimed

- Admissions named in the node: Lean core host; carrier (`List Int` histories, `Int` triples for
  triangle cochains); supplied budget, index list and reports; `qabs` as absolute value;
  `Decidable` and `DecidableEq` instances for the decided fixtures; the empty-history convention.
- Integer data only. No real-valued claim.
- The step bound is attained for `B = 1`. Attainment for other budgets is open (node).
- Not carried: the two-point fiber minimax and its online monotonicity (in `FiberMinimaxAcceptor`
  and `ComponentReports.fiber_diameter_le`, DER-153), the cycle L1 residual theorems, the generic
  non-injective left-inverse lemma, other `LggrVIII` sections.
- `regrouping_prefix_scope` is a fixture with a reading attached. The reading (prefix scope, not a
  failure of associativity) is the node's; the theorem states only the three verdicts.
- The neighbours DER-57, TFQ-0641, DER-153 and DER-38 are cited, not imported.

## §7. Discrepancies

None found between the DAG statement and the Lean source for the statements read.

## 2026-11-15 source correspondence addendum

The historical inventory above described an earlier snapshot. The current DAG already contains the canonical Rust prefix_endpoint module. [C06-C10 source recovery](lggr_history_recovery/README.md) adds exact published-source bridges, a guarded canonical runtime adapter and native replay. The original receipt is unchanged. This addendum supersedes the earlier no-Rust inventory for these claims without changing its historical record.

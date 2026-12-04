---
id: "DER-251"
code: "TFQM-SINK-TOTALISED-PARTIAL-DYNAMICS"
title: "Sink-Totalised Partial Dynamics, State-Relative Swaps, Trace Components and the Depth-r Bounded Counter"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "3_POST_SEAL_SEPARATION_AND_RETENTION"
lean_module: "WitnessedDifference.SinkTotalisedDynamics"
lean_file: "fm/lean/Math/WitnessedDifference/SinkTotalisedDynamics.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_sink_totalised_dynamics_verification.json"
parents:
  - "OWE-01"
  - "DER-39"
  - "DER-34"
  - "DER-42"
  - "TFQ-0664"
children: []
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g08/tests/test_sink_totalised_dynamics_mutations.rs"
ledger_rows:
  - "N14"
  - "N15"
  - "N16"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-251: Sink-Totalised Partial Dynamics, State-Relative Swaps, Trace Components and the Depth-r Bounded Counter

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layers: formal distinction and operational specification. No physical or causal reading.

Setting: a partial machine `step : S -> A -> Option S` with reports `report : S -> L`. A word `w`
run from `s` is `prun step s w : Option S` (unavailable as soon as one step is `none`); its answer
is `answer step report s w : Option L`.

In plain English, five things:

1. Totalising with a sink. Add one absorbing state `none` reporting `none`. Two states are
   partially equivalent (every word is unavailable from both, or available from both with equal
   end report) exactly when they are behaviourally equal in the totalised machine. The sink is
   alone in its class and its class is absorbing.
2. Shortest distinguishing word. On a `Nat`-coded machine with a declared alphabet, if some word
   separates two states' answers, there is a separating word that is no longer and below whose
   length all words over the alphabet agree. Task: separate two partial answers. Comparison class:
   words over the declared alphabet. Cost: word length. The minimum is relative to a given
   separating word.
3. State-relative swap. Letters `a`, `b` are independent at `s` when both orders are available and
   end in partially equivalent states. Independence makes `a b u` and `b a u` give the same answer
   for every `u`. It is a property of the state: a swap valid at the start need not be valid after
   another prefix.
4. Bounded counter at depth `r` (add always legal, remove refused at 0). Two counts accept the
   same words of length at most `r` iff `min a r = min b r`. For `a < b` the separator is `a + 1`
   removals. Task: separate continuation legality of two counts with distinct clips at depth `r`.
   Comparison class: all add/remove words. Cost: word length. Minimum: `min(a, b) + 1`.
5. Macro-word simulation. A local square between a source step and a target word lifts to every
   word, unavailable steps included.

## §2. Derivation

Totalisation. `prun_cons`, `prun_append`; `sink_absorbing`; `trun_some` (the totalised run from
`some s` is the partial run), `trun_eq_bind`, `tobs_trun`. `partial_equiv_iff_behavioral` and
`partial_equiv_iff_class_eq` (equal `BehavioralQuotient` classes, DER-39). `answer_none_iff`.
`sink_alone : BehavioralEq .. x none <-> x = none`; `class_eq_sink_iff` (a class is the sink class
iff its readout is `none`); `sink_class_absorbing`; `some_class_ne_sink`. Live classes:
`liveReport_liveOf`, `liveStep_liveOf` (the partial operation on live classes is `none` exactly
on unavailable steps and otherwise lands in the class of the target); `partial_equiv_step`;
`behavioral_eq_run`.

Shortest word. Coding `Option Nat` into `Nat`: `code_injective`, `runWord_code`, `coded_answer`,
`coded_answer_eq_iff`. `least_false` (least index where a Boolean predicate fails).
`shortest_distinguishing_word` applies `Wd2.shortest_separating_word` and `word_kernel_agreement`
of `FiniteDistinction` (DER-34) to the coded totalised machine. `availability_distinguishes`: a
word unavailable from one state and available from the other separates the answers;
`avail_fixture`.

Swap. `independent_iff_class`; `orders_enable_singles`, `independent_enables_singles` (both
two-step orders defined make all four single steps defined); `unavailable_not_independent`,
`distinguished_not_independent`, `unavailable_or_available` (the three outcomes are predicates
with exclusivity, not a total classifier); `independent_swap_answer`; `independent_symm`;
`raw_commute_independent` (the global raw commutation of
`GuardedHistoryCoherence.commuting_swap_preserves_run`, DER-42, implies independence wherever one
order is available).

Traces at a fixed start `s0`. `swapAt_symm`, `traceStep_symm`, `traceRel_trans`, `traceRel_head`,
`traceRel_symm`. `traceStep_class`, `trace_class_invariant` (related words end in the same
behavioural class), `trace_enabled`, `trace_end_partial_equiv`; in exact-state mode
`traceStep_exact`, `trace_exact_invariant` (same raw end state). Fixtures: `same_row_partial_equiv`,
`diamond_independent`, `diamond_protected_step`, `diamond_not_exact` (the two modes differ),
`diamond_context_sensitive`, `diamond_distinguished`; `ctx_exact_step` and `ctx_swap_not_reused`
(the enabled word `[2,1,0]` is not trace-related to `[2,0,1]` in either mode).

Counter. `clip_values : (exists c, min c r = k) <-> k <= r` characterises the values by `k <= r`; that there are `r + 1` of them is the finite-cardinality inference, not a named theorem. `short_words_legal`,
`removals_refused`, `separating_removals` (for `a < b`: `a + 1` removals are refused from `a` and
accepted from `b`), `separator_minimal` (every word of length at most `min a b` is accepted from
both), `isSome_of_eq_some`, `legal_classes_iff_clip`, `separator_within_depth :
min a r != min b r -> min a b + 1 <= r`. Report machine: `observe_native` (the clipped report
machine agrees with the native count model on every word), `depth_zero_exhausted`, `native_guard`,
`native_ok_short`, `report_separator`, `report_separator_minimal`.

Simulation. `exact_macro_words`, `exact_macro_answers`; `extension_keeps_defined` (an extension
keeps every defined run) and `extension_adds_availability` (and may add availability).

## §3. Lean Correspondence

Module `WitnessedDifference.SinkTotalisedDynamics` in `fm/lean/Math/WitnessedDifference/SinkTotalisedDynamics.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_sink_totalised_dynamics_verification.json`: 71 theorems, axiom tally Quot.sound: 1; Quot.sound, propext: 20; none: 25; propext: 25. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 71 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`prun_cons`, `prun_append`, `sink_absorbing`, `trun_some`, `trun_eq_bind`, `tobs_trun`, `partial_equiv_iff_behavioral`, `partial_equiv_iff_class_eq`, `answer_none_iff`, `sink_alone`, `class_eq_sink_iff`, `sink_class_absorbing`, `some_class_ne_sink`, `liveReport_liveOf`, `liveStep_liveOf`, `partial_equiv_step`, `behavioral_eq_run`, `code_injective`, `runWord_code`, `coded_answer`, `coded_answer_eq_iff`, `least_false`, `shortest_distinguishing_word`, `availability_distinguishes`, `avail_fixture`, `independent_iff_class`, `orders_enable_singles`, `independent_enables_singles`, `unavailable_not_independent`, `distinguished_not_independent`, `unavailable_or_available`, `independent_swap_answer`, `independent_symm`, `raw_commute_independent`, `swapAt_symm`, `traceStep_symm`, `traceRel_trans`, `traceRel_head`, `traceRel_symm`, `traceStep_class`, `traceStep_exact`, `trace_class_invariant`, `trace_enabled`, `trace_end_partial_equiv`, `trace_exact_invariant`, `same_row_partial_equiv`, `diamond_independent`, `diamond_protected_step`, `diamond_not_exact`, `diamond_context_sensitive`, `diamond_distinguished`, `ctx_exact_step`, `ctx_swap_not_reused`, `clip_values`, `short_words_legal`, `removals_refused`, `separating_removals`, `separator_minimal`, `isSome_of_eq_some`, `legal_classes_iff_clip`, `separator_within_depth`, `observe_native`, `depth_zero_exhausted`, `native_guard`, `native_ok_short`, `report_separator`, `report_separator_minimal`, `exact_macro_words`, `exact_macro_answers`, `extension_keeps_defined`, `extension_adds_availability`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_sink_totalised_dynamics_mutations.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`.

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic (List, Option, Quotient, Quot.sound/propext).
- from `DER-39` (derives): imports BehavioralQuotient; partial equivalence is BehavioralEq of the sink-totalised machine, and quotient_eq_iff_behavioral_eq, quotient_run, behavioral_eq_action carry the class statements.
- from `DER-34` (derives): imports FiniteDistinction; shortest_distinguishing_word applies Wd2.shortest_separating_word and word_kernel_agreement to the Nat-coded totalised machine.
- from `DER-42` (derives): imports GuardedHistoryCoherence; the partial run is its run, the counter guard is its countStep, and raw_commute_independent relates commuting_swap_preserves_run to the state-relative swap.
- from `TFQ-0664` (extends_to): the depth-2 clip and removal answers of NativeFutureCompression extend to the depth-r counter (r+1 classes, separator min(a,b)+1); cited, not imported.

## §5. Source Provenance and Differences

Recorded in the node: core-only reconstruction of TFQM@127b1519
`code/rust/src/category_theory/finite_continuation.rs`, `finite_independence.rs`,
`finite_trace.rs`, `bounded_counter.rs`, `finite_simulation.rs` and
`code/rust/quality/category_homology/proofs/FiniteIndependence.lean`, `FiniteSimulation.lean`,
with the PFP@8050c66 twins under `code/rust/core_category_theory/src`. The node notes that the
Rust side states only checked procedures.

Differences recorded in the node: no BFS, parent pointers, work limits, certificate replay or
resource refusal are modelled; the three swap outcomes are predicates with exclusivity, not a
total classifier; the shortest-word statement is over `Nat`-coded machines; the counter holds for
every `r : Nat`; the extension lemma needs no injective map.

## §6. Limits and What Is Not Claimed

- Admissions named in the node: Lean core host; chosen carriers; the declared alphabet as
  `List Nat`; `DecidableEq` on `Nat`. The node names only `S0_lean_core_host` from the catalog;
  the partial step function is supplied data of each statement.
- `clip_values` characterises the values of `min c r` by `k <= r`; "exactly `r + 1` values" is the
  finite-cardinality inference from that characterisation (the set `{0, .., r}` has `r + 1`
  elements), not a named cardinality theorem.
- The shortest distinguishing word is relative to a given separating word. An a priori bound on
  its length is open (node).
- OPEN/OWED (node): a total decision procedure for the swap outcome (needs a finite-search
  bound); the BFS completeness claim of the source.
- The legacy Rust is named as source, not ported: no Rust file under `code/rust/src` names this
  node.
- The counter is a specified machine with a guard. It is used here as a test case for the
  quotient; it is not a derivation of counting.

## §7. Discrepancies

No disagreement in content. One wording note: the DAG statement says "min c r takes exactly r+1
values (clip_values)". The Lean theorem is `clip_values (r k : Nat) : (exists c, min c r = k) <-> k <= r`,
which characterises the set of values as `{0, .., r}`. That set has `r + 1` elements, but the
module has no theorem that states the number `r + 1` as a cardinality: the count `r + 1` is a
finite-cardinality inference from `clip_values`, not a named theorem.

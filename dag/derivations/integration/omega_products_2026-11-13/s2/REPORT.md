# S2 implementation and evidence

The user approved the [S2 proposal](../S2_PROPOSAL.md) and authorized
implementation, checks, commit, push, and a PR. S2 is implemented as the
separate `omega.finite.v1` Rust profile. S3 is not implemented or authorized
by this result. The proposed 44-hour allowance is a scope ceiling; this report
does not claim measured human effort or a performance advantage.

## Implemented result

[The executable profile](../../../../../code/rust/autop_s2/README.md) documents
accepted syntax, CLI commands, wire values, resource accounting, provenance,
and limitations. [contract.json](../../../../../code/rust/autop_s2/contract.json)
is committed into each receipt by SHA-256.

- Immutable structural records, nominal entity snapshots and IDs, finite enums,
  checked Nat64 arithmetic, Bool, bit masks, and explicit Option.
- Named nonrecursive pure functions and receiver methods lowered to ordinary
  calls. Identity equality and snapshot equality are separate operations.
- Set relations, checked declared keys, selection, deduplicating projection,
  explicit equijoin, union, count, sum, and deterministic choose_min.
- One terminal C5 action, a host-only board/version/state capability, and
  deterministic source-bound lowering to the unchanged S1 profile.
- Rechecking recomputes public evaluation/lowering and checks C5 evidence using
  S1's independent checker and the issued-reading ledger. Changing all public
  hashes and resealing both envelopes cannot transplant an unissued reading.
- CLI examples for pure queries and both hidden-chord fixtures, with explicit
  fresh-fixture replay and refusal to overwrite output files.

The two public-board demonstrations select `left_face`, read price 1, with
edit masks 4 and 1 respectively; each reserves edit price 1. The free
outer-parity offer remains uninformative. A separate `chord_only` action shows
that filtering the catalogue changes the offered comparison class and can
raise price or stop at the budget. The language never upgrades that result to
an optimum over removed offers. A post-read stop retains actual read spend.

This is a newly reconstructed implementation, using S1 merge
`791ac3c6756d78eb28e5e895e7f55f4d5ce1218f` and branch base `4729e960`.
The read-only Anomalon revision is
`a3303b18e23ca76ee95bdb864c8292b19657eda5`, with exact source paths/pins in
the proposal and [source_pins.tsv](../source_pins.tsv). Legacy projects were
not imported, modified, or built. S1 source, historical evidence, and reviewed
mathematical receipts remain unchanged.

## Syntax and limit refinements within the agreed slice

The runnable spelling adds semicolons, explicit function/entry invocation with
JSON arguments, relation aliases such as `relation Offers: Offer key(...)`,
and a terminal effect form. `choose_min` requires a scalar tuple distinguishing
all distinct rows; ambiguous ties refuse even outside the minimum. Functions
are first-order; ordinary records cannot carry capabilities or evidence types.

Row and value-node bounds count cumulative allocation conservatively, so they
also enforce the proposed live bounds without garbage-collection accounting.
Immutable values share references; serialization still meters expanded output.
The step ledger counts the operations specified in the contract. It reserves
4096 serialization steps/bytes for a pure result envelope, or 65,536 for a C5
terminal result before observing. These are reservations, not evidence-byte
measurements. Actual saved evidence sizes are in [results.json](results.json).
Limits can stop a workload before another individual maximum is reached.

Input JSON is separately bounded at 1 MiB and preflighted for depth/node count.
Malformed input, duplicate JSON keys, NULL, floats, negative integers, unknown
fields, cycles, forged capability arguments, and unsupported SQL bags refuse.
Arithmetic overflow and exhausted resources stop explicitly. The authority is
a deterministic immutable fixture with private hidden state, not physical
hardware or protection from hostile native code.

## Verification

The machine-readable final commands, counts, durations, source hashes, and
evidence sizes are recorded in [results.json](results.json). Raw local command
logs are under `.lake/s2_validation_20261113/`; they are not historical evidence
rewrites. The `local-gate` wrapper is unavailable on this laptop, so its exact
underlying build/execution commands are run directly. The new required
`autop_s2` gate watches its crate, S1, Cargo manifests, and the gate file, and
the existing gate-configuration test checks that dependency list.

| Final check | Actual result | Elapsed seconds |
|---|---|---:|
| Offline workspace build | Passed | 1.83 |
| Offline workspace tests | 3472 passed, 0 failed, 6 ignored | 232.41 |
| Required S1 gate, including its Lean comparison | 15 passed, 0 ignored | 8.43 |
| Required S2 gate | 20 passed, 0 ignored | 24.80 |
| Existing C5 tests with all Lean censuses enabled | 10 passed, 0 ignored | 2.78 |
| Pinned `lake build` | Passed, 385 jobs (incremental) | 1.49 |
| Three reviewed C5 Lean receipts | Passed, 25 declarations | 12.68 |

Four of the workspace's six ignored tests were explicitly run above and
passed. The two remaining exclusions are the existing historical audit-gate
test and the opt-in 42-Lean-mutant suite; they were not silently enabled or
reported as passing. Test counts overlap across commands; they should not be
added together. Command times are laptop wall-clock observations, not
interpreter benchmarks. The saved JSON evidence totals **11,647 bytes**
(including the three-module Lean report); the individual sizes and hashes are
recorded separately from serialization reservations.

The finite semantic checks are separate from the ordinary replay checker:

| Evidence | Coverage and conclusion |
|---|---|
| Independent set oracle | All 16 relations on the four binary rows, all 256 relation pairs: selection, projection, union, join; aggregates on all 16 inputs |
| Methods | Receiver call, explicit static call, and independent ordinary function agree on 32 identity/version cases |
| C5 lowering corpus | 1024 carrier/mask cases; 392 both-feasible public cases × 64 price triples × two hidden values = 50,176 checked executions; 120 outside-domain residual cases |
| C5 carrier histogram | Minimum edit costs 0/1/2/infeasible have counts 256/512/120/136 |
| Evidence attacks | Source, input, entry, request, contract, work, fuel, generated source, version, reading, certificate and price mutations, including resealed/transplanted envelopes |
| Resource stops | 65×65 join stops on candidate 4097 before inserting an excessive row; cumulative rows stop at 16,384; JSON nodes, depth, fuel and output bytes remain bounded |
| Effect boundary | Forged/mismatched/stale capability or failed public query produces no read; post-read edit-budget/overflow stops preserve spend |

Ordinary `EvaluationReplayed` uses the same evaluator and is not an independent
proof of that evaluator. These finite oracles provide bounded executable
evidence. They establish no language-wide preservation theorem, hardware speed
advantage, general mathematical reconstruction, or physical witnessing.

## Lean statement and axiom boundary

S2 adds no Lean declaration. The pinned Lean 4.33.0 build checks the existing
default targets. Fresh verification of the three existing C5 module receipts
is recorded in [lean_checks.json](lean_checks.json): 9 + 7 + 9 public theorem
declarations, with axiom dependencies within `propext` and `Quot.sound`; no
`Classical.choice` or new axiom is introduced.

The relevant existing statements are conditional finite specifications:

1. `WitnessedDifference.EditableChordSquare.minimumCost_spec`: for a supplied
   mask and five-edge assignment, `none` means no permitted repair; `some n`
   means a permitted edit of cost n exists and every permitted repair costs
   at least n. Its comparison class is permitted edge edits; cost is flip count.
2. `WitnessedDifference.HiddenChordSquare.observation_resolves_iff`: assuming
   both hidden completions have finite minimum costs, a decoder choosing a
   minimum edit for each completion exists exactly when the report separates
   the two hidden values. The report type has decidable equality.
3. `WitnessedDifference.PricedHiddenChordSquare.cheapest_adaptive_policy`:
   under those same feasibility hypotheses and supplied natural prices for
   three separating instruments, one cheapest read attains the least
   worst-case read price among repair-correct adaptive policies (including
   repeat reads). `adaptiveOpt_eq_cheapest` identifies the reusable model's
   optimum with that finite price. Equal unit edit costs add one to the total.

Each of these named statements uses `propext` and `Quot.sound`; the fresh JSON
lists dependencies for every checked declaration. Their exact statements are
in the owning Lean modules. They do not prove S2 parsing, type soundness,
relational algebra, source lowering, or resource preservation. General formal
language proofs remain S3 work, subject to a separate agreement.

# Seat-cover correspondence for the Woland research profile

A compatible family of functions on overlapping seat contexts determines a unique global function on their union. Gauge-valued replies allow one flip per seat, so their gluing problem has a different witness. A separator for a sign instance rules out gauge glue when the seats cover its edges and each seat is locally valid. Disagreement between seats can also occur on a solvable instance. The path fixture below exhibits that distinction.

## Revisions

| Estate | Commit |
| --- | --- |
| omega_codex | 447152ae177badf34cf890346231051eee4df7b0 |
| anomalon | 47ea67f90983dbe590c0fbea7325b1f17f17f9e6 |

## Source objects

| Path in omega_codex | Git blob |
| --- | --- |
| dag/derivations/integration/woland_seat_cover_2026-11-16/PROPOSAL.md | cac4612474523db0d3aad6c3566d7494fd768250 |
| lean4/WitnessedDifference/SeatCoverGluing.lean | 4d8d6b9100d1e67a13331d2f82de1445f5be0a20 |
| code/rust/src/checks/checks_g09/tests/test_woland_seat_cover_proposal.rs | bc779bb1f2b9dbcbea9dfcd68b56a446036c9d5d |
| lean4/WitnessedDifference/ComponentReports.lean | 27eacfa7c034e2130427985bdfddab6c128ac377 |
| lean4/WitnessedDifference/F2WitnessTrichotomy.lean | 3fc8db56738833ee72230194e889385be7770bbb |

The claim and gap tables reproduce the classifications in the pinned proposal. Labels describe the upstream claim on its terms. In particular, the connected-context converse has a bounded finite Rust check and an open general Lean statement. The typed reply parser is planned work. Source identification and fresh tool executions have separate records. [Seat-cover proposal](https://github.com/dbccpage/omega_codex/blob/447152ae177badf34cf890346231051eee4df7b0/dag/derivations/integration/woland_seat_cover_2026-11-16/PROPOSAL.md) · [Lean target](https://github.com/dbccpage/omega_codex/blob/447152ae177badf34cf890346231051eee4df7b0/lean4/WitnessedDifference/SeatCoverGluing.lean) · [Finite Rust cross-check](https://github.com/dbccpage/omega_codex/blob/447152ae177badf34cf890346231051eee4df7b0/code/rust/src/checks/checks_g09/tests/test_woland_seat_cover_proposal.rs)

## Claims

| Id | Upstream statement | Upstream classification | Evidence in the proposal |
| --- | --- | --- | --- |
| WSC-01 | Finite carrier, finite seats, finite alphabet; membership is decidable | admitted primitive | Lean core `Nat`, `Bool`, `Fin` |
| WSC-02 | Seat cover `(X, Σ, U_s, B)`, contexts declared by the host | derived definition | this proposal; Lean `SeatCover` |
| WSC-03 | Seat section; seat verdict section with a closed verdict alphabet | derived definition | this proposal |
| WSC-04 | Finite seat covers glue uniquely without choice when compatible | proved theorem | `WitnessedDifference.SeatCoverGluing.finite_seat_cover_glues_uniquely` |
| WSC-05 | A global table forces pairwise compatibility | proved theorem | `WitnessedDifference.ComponentReports.compatible_of_restricts` |
| WSC-06 | Gauge seat section (F2, one flip per seat) | derived definition | this proposal; Lean `GaugeGlues` |
| WSC-07 | Overlap cochain `c` on the nerve; a non-constant difference is a conflicting overlap that forbids glue | derived definition | this proposal; Lean `OverlapConstant`, `conflicting_overlap_forbids_glue` |
| WSC-08 | Gauge glue iff one seat gauge explains every overlap difference, that is `c = d0 g` on the declared nerve | proved theorem | `WitnessedDifference.SeatCoverGluing.gauge_glues_iff_overlap_coboundary` |
| WSC-09 | `c` is a coboundary iff no separator `z` (`d0ᵀz = 0`, `<c,z> = 1`) | proved theorem | `WitnessedDifference.F2WitnessTrichotomy.image_iff_no_separator` |
| WSC-10 | Edge-covering, locally valid seats cannot glue when the instance has a separator (one direction only) | proved theorem | `WitnessedDifference.SeatCoverGluing.separator_forbids_seat_glue` |
| WSC-11 | Converse: coboundary instance and connected contexts imply glue; without connectedness it is false (`seat_no_glue_is_not_instance_obstruction`) | conjecture | paper argument above; finite check holds for three seats on three points over the path and triangle instances (`test_woland_seat_cover_proposal`); Lean OPEN (G4) |
| WSC-12 | Ambiguity: uncovered points; `2^(k-1)` sections for a nerve with `k` components | derived definition | this proposal; counted by wo_002 |
| WSC-13 | `solve_coboundary` / `parity_certificate` decide WSC-09 on a finite graph | deterministic computation | anomalon `omega_engine/crates_rs/omega_homology/src/graph_f2.rs` `solve_coboundary` (`:300`), `parity_certificate` (`:305`); no Lean correspondence |
| WSC-14 | Bulgakov's book as a cohomological optimizer of posets and presheaves | conjecture | analogy only; no source defines it (G9) |
| WSC-15 | "Optimizer": an objective with a descent step | absent | nearest object `minimum_hamming_residual` (`graph_f2.rs:320`); not an update rule (G5) |
| WSC-16 | Quorum (k of n seats) | undefined host policy | anomalon `omega_engine_woland/use_cases/teamwork_schedule.py` `until_quorum`; not a gluing condition (G10) |
| WSC-17 | Runtime-to-model correspondence | open obstruction | anomalon `omega_engine_woland/documentation/formal_operad_contract.md` ("remains open"); a correspondence table would be a map, not a proof (G7) |
| WSC-18 | Seat output to section map with a typed refusal for every malformed reply | deterministic computation | planned in wo_002; no lemma (G3) |

## Gaps

| Id | Upstream gap | Disposition at the upstream pin |
| --- | --- | --- |
| G1 | Seat site | defined for finite covers (WSC-02); a poset of scenes is not defined |
| G2 | Verdict presheaf | defined for function sections and F2 gauge sections only (WSC-03, WSC-06); general presheaves stay with anomalon `finite_report_gluing::classify_presheaf_gluing` |
| G3 | Seat output to section | wo_002 implements the parser; no lemma |
| G4 | Pairwise agreement versus global section for the swarm instance | WSC-08 and WSC-10 proved; WSC-11 open; the reverse without connectedness refuted by a countermodel |
| G5 | Optimizer | absent (WSC-15) |
| G6 | Detector adequacy for seat disagreement | open; anomalon `adequacy.rs` never returns `Adequate` |
| G7 | Runtime-to-model correspondence | open (WSC-17); the anomalon correspondence table (wo_001 STORY-003) is not in this slice |
| G8 | DDC operand semantics | open; no map from operand choice to a change in verdicts |
| G9 | Analogy versus derivation | the Bulgakov framing stays a conjecture (WSC-14) |
| G10 | Quorum | undefined host policy (WSC-16) |

## Runtime bindings

These declarations exist in the pinned Anomalon sources. A reusable kernel is a place to implement a typed seat check. The general presheaf and rational Čech cases describe adjacent models. The research profile still needs a typed seat-reply parser. Follow the reachability inventory for the operational path and the W01 execution record for fresh checks.

| Observable boundary | Source path | Declaration | Role at this revision |
| --- | --- | --- | --- |
| function_cover | omega_engine/crates_rs/omega_sheaf_theory/src/finite_report_gluing.rs | FunctionCover | kernel |
| function_glue | omega_engine/crates_rs/omega_sheaf_theory/src/finite_report_gluing.rs | glue_on_union | kernel |
| glue_decision | omega_engine/crates_rs/omega_sheaf_theory/src/finite_report_gluing.rs | FunctionGlueDecision | kernel |
| glue_replay | omega_engine/crates_rs/omega_sheaf_theory/src/finite_report_gluing.rs | verify_function_glue | kernel |
| presheaf_classification | omega_engine/crates_rs/omega_sheaf_theory/src/finite_report_gluing.rs | classify_presheaf_gluing | adjacent model |
| presheaf_receipt | omega_engine/crates_rs/omega_sheaf_theory/src/finite_report_gluing.rs | PresheafGlueReceipt | adjacent model |
| constant_claims | omega_engine/crates_rs/omega_woland/src/gluing_wal.rs | check_presheaf_gluing | local claim check |
| nerve_solve | omega_engine/crates_rs/omega_homology/src/graph_f2.rs | solve_coboundary | kernel |
| separator | omega_engine/crates_rs/omega_homology/src/graph_f2.rs | parity_certificate | kernel |
| minimum_repair | omega_engine/crates_rs/omega_homology/src/graph_f2.rs | minimum_hamming_residual | kernel |
| gauge_replay | omega_engine/crates_rs/omega_symbol_game_runtime/src/f2.rs | GaugeBoard | independent classifier |
| woland_checker | omega_engine_woland/infrastructure/symbol_game_checker.py | SymbolGameCandidateChecker | host checker |
| rational_cech | omega_engine/crates_rs/omega_sheaf_theory/src/cech.rs | compute_cech_h1_obstruction | adjacent model |
| quorum | omega_engine_woland/use_cases/teamwork_schedule.py | seat_decision | host policy |
| seat_reply_parser | omega_engine/crates_rs/omega_woland/src/seat_cover.rs | SeatReply | seat parser |

## Finite controls

The host enumerates the eight triples in lexicographic order. The contexts are AB, BC and AC, in that order. Each projects to both bits on its shared variable. The free AC relation in the path supplies no instance constraint. That third seat still reports values at A and C. One common assignment and one independently chosen flip for each seat would have to match all three of the supplied replies. Here all contexts cover the two path edges together and the replies satisfy every edge internal to each context. The discrepancy appears on the cycle of seat overlaps.

| Case | AB | BC | AC | Ordered seat replies | Offered assignment | Assignments checked | Instance sections | Seat finding |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| equality | equal | equal | equal | - | 001 | 8 | 000,111 | - |
| twist | equal | equal | different | - | - | 8 | none | - |
| solvable_path | equal | equal | free | 00,00,01 | - | 8 | 000,111 | SEATS_DISAGREE |

The offered 001 violates BC and AC on the equality instance. The other two triples listed for that instance still satisfy all its relations. The validator separately returns the overlap projections, violating pairs and gauge-glue finding. W02 can feed these exact inputs to its bound host checker. [W01 plan](../../omega_engine_ppo/plans/sprints/w01/sprint_w01_plan.md) · [Triangle in the swarm specification](../../omega_engine_ppo/swarm/swarm.md#4-local-checks-and-the-global-join)

## Offline source fixture

The local integration tests reconstruct a Git repository from the five reviewed source files. Every blob must match the independent pins above. The receipt gives the supplied commit, reviewed upstream commit and whether the commits match. A content-identical fixture commit can exercise the inventory checks. The Lean and Rust execution records identify the checkout on which those tools ran.

To reproduce the [test archive](../tests/swarm/fixtures/seat_cover_sources.zip), run this command in an omega_codex checkout. It writes the archive in that checkout. Only the five named files occur in it.

```powershell
git -c core.autocrlf=false archive --format=zip -o seat_cover_sources.zip 447152ae177badf34cf890346231051eee4df7b0 -- dag/derivations/integration/woland_seat_cover_2026-11-16/PROPOSAL.md lean4/WitnessedDifference/SeatCoverGluing.lean code/rust/src/checks/checks_g09/tests/test_woland_seat_cover_proposal.rs lean4/WitnessedDifference/ComponentReports.lean lean4/WitnessedDifference/F2WitnessTrichotomy.lean
```

## Model object map

Codex pin `447152ae177badf34cf890346231051eee4df7b0`. This section names the code symbol for each seat-cover object. The `gluing_wal.rs` row is a second home of the constant-claim log.

| Model object | WSC | Code path | Symbol | Status |
| --- | --- | --- | --- | --- |
| Seat cover, function sections | WSC-02 | omega_engine/crates_rs/omega_sheaf_theory/src/finite_report_gluing.rs | `FunctionCover` | implemented |
| Function glue | WSC-04 | omega_engine/crates_rs/omega_sheaf_theory/src/finite_report_gluing.rs | `glue_on_union` | implemented |
| Function replay | WSC-05 | omega_engine/crates_rs/omega_sheaf_theory/src/finite_report_gluing.rs | `verify_function_glue` | implemented |
| Constant-claim log, second home | WSC-05 | omega_engine/crates_rs/omega_woland/src/gluing_wal.rs | `check_presheaf_gluing` | implemented |
| Nerve solve | WSC-13 | omega_engine/crates_rs/omega_homology/src/graph_f2.rs | `solve_coboundary` | implemented |
| Separator | WSC-09 | omega_engine/crates_rs/omega_homology/src/graph_f2.rs | `parity_certificate` | implemented |
| Nearest repair, not an optimizer | WSC-15 | omega_engine/crates_rs/omega_homology/src/graph_f2.rs | `minimum_hamming_residual` | implemented |
| Independent gauge classifier | WSC-13 | omega_engine/crates_rs/omega_symbol_game_runtime/src/f2.rs | `GaugeBoard` | implemented |
| Woland symbol-game checker | WSC-13 | omega_engine_woland/infrastructure/symbol_game_checker.py | `SymbolGameCandidateChecker` | implemented |
| Presheaf gluing, outside the seat model | WSC-03 | omega_engine/crates_rs/omega_sheaf_theory/src/finite_report_gluing.rs | `classify_presheaf_gluing` | implemented |
| Rational Cech, not the F2 model | WSC-09 | omega_engine/crates_rs/omega_sheaf_theory/src/cech.rs | `compute_cech_h1_obstruction` | implemented |
| Quorum host policy | WSC-16 | omega_engine_woland/use_cases/teamwork_schedule.py | `seat_decision` | host policy |
| Seat reply parser | WSC-18 | omega_engine/crates_rs/omega_woland/src/seat_cover.rs | `SeatReply` | implemented |
| Seat gluing replay | WSC-05 | omega_engine/crates_rs/omega_woland/src/seat_cover.rs | `replay_seat_gluing` | implemented |
| Out-of-model guard | WSC-11 | omega_engine/crates_rs/omega_woland/src/out_of_model_guard.rs | `guard_seat_gluing` | implemented, checked |
| Endpoint E2 falsifier | WSC-11 | omega_engine/crates_rs/omega_woland/src/sign_gauge_endpoints.rs | `tally` | implemented, checked |

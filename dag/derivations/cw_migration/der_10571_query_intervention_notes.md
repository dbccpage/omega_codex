# DER-10571 · M20 query and intervention notes: file bindings and finite bounds

**Status:** DERIVED / LEAN4_AND_RUST_VERIFIED  
**Code:** `CW-M20-READMES`  
**Layer:** `3_POST_SEAL_SEPARATION_AND_RETENTION`  
**Research map:** `N15`  
**Terms:** `S0_lean_core_host`  

## What is counted

A binding is one named directory with one `README.md` and its three role targets. A historical case is one case in a cited test target, counted once for that target. A read of the README bytes is a third event. None of these counts substitutes for another.

The directory list and module owners follow `dag/derivations/cw_migration/der_10568_bulk_registration.md`. The sizes and SHA-256 digests below record the checked host inventory. The historical test record follows `atlas/atlas_claim_ledger.md` and the `DER-10571` record.

## Bindings

Directory base: `dag/derivations/cw_migration/source/`. Append `/README.md` to each directory. In the three target columns, the archived destination prefixes are `../../../lean4/`, `../../../code/rust/src/`, and `../../../code/rust/tests/`, respectively.

| Directory | Bytes | SHA-256 | Lean | Rust source | Rust test |
|---|---:|---|---|---|---|
| `action_dependent_query_planning` | 2990 | `60c8c3de959e97846d0844b2bd114d43daf88b2a8aa128c21a7cb39bb382bcc3` | `InterventionPlanning.lean` | `intervention_planning.rs` | `intervention_planning.rs` |
| `adaptive_query_depth` | 2497 | `ee698ed60b63e478de687dcb1475febd700ac34ac05ef8e120062091aae86bf1` | `AdaptiveQueries.lean` | `adaptive_queries.rs` | `adaptive_queries.rs` |
| `certified_guarded_transition_planner` | 4388 | `4eff49dbc8fc682962f1a63acc9362bf737e153782c609b585c41572d1244865` | `CertifiedGuardedTransitionPlanner.lean` | `certified_guarded_transition_planner.rs` | `certified_guarded_transition_planner.rs` |
| `coarsest_intervention_quotient` | 2474 | `01acfde7f7e5bec436b84a3015a94b46b3d13d8148dca733587ce143286c7fea` | `InterventionPlanning.lean` | `intervention_planning.rs` | `intervention_planning.rs` |
| `exact_intervention_quotient` | 2469 | `9973a4eaa5280cf290bc5ec5a85ab30914b23a3131a9b3bd28b6a710e1aa63b3` | `InterventionPlanning.lean` | `intervention_planning.rs` | `intervention_planning.rs` |
| `finite_prefix_budget` | 1740 | `176a0516767789e01439e574f4850f11899c32bce6065c60dfb2da27c61006fd` | `FinitePrefixBudget.lean` | `prefix_budget.rs` | `prefix_budget.rs` |
| `guarded_update_invariant` | 2033 | `490b72cc784066f93103d05601bd101bf92129159d72030295061f02e2276d62` | `ReportFibers.lean` | `guarded_updates.rs` | `guarded_updates.rs` |
| `intervention_abstraction` | 3112 | `b1cc06670274eb4f75c2d0cf5eedfc167ecc97c9fb510c5dc5ad3568c1a946eb` | `InterventionPlanning.lean` | `intervention_planning.rs` | `intervention_planning.rs` |
| `intervention_correction_window` | 2745 | `b54d72918ef2cc9b3dae68d8e35c46c740d916c8934d4d61087d4289049a3db8` | `InterventionPlanning.lean` | `intervention_planning.rs` | `intervention_planning.rs` |
| `intervention_cost_certificate` | 3407 | `16efdcf0754e4ae0d17d99d9eb6d1c1342c69bd04b749ca883d68c14118a9fdb` | `InterventionPlanning.lean` | `intervention_planning.rs` | `intervention_planning.rs` |
| `intervention_enclosure_deadline` | 2511 | `a10fbe3b7d04b6350acf0505706ea96e8707fbc55a301082ce51bc9792abb641` | `InterventionPlanning.lean` | `intervention_planning.rs` | `intervention_planning.rs` |
| `intervention_enclosure_threshold` | 2725 | `3eedaa919eee91eb93aa3f5cc21c84388eb389a221b8c90a621420311c40b7e5` | `InterventionPlanning.lean` | `intervention_planning.rs` | `intervention_planning.rs` |
| `intervention_enclosure_updates` | 3050 | `d26148bcb3da53838483a3cbd737522e5bad4654ca28553ab9746f482e0b54b6` | `InterventionPlanning.lean` | `intervention_planning.rs` | `intervention_planning.rs` |
| `intervention_refusal_certificate` | 3161 | `bb6d187a1fdfe9ea534dd09d05831f4df3d124bd9ba91342b8744160aadb50f2` | `InterventionPlanning.lean` | `intervention_planning.rs` | `intervention_planning.rs` |
| `intervention_transition_support` | 2876 | `7dda6dffc4b849d2d26d42a8409ae7605c706b486916ef299f2738b2ef69bccb` | `InterventionPlanning.lean` | `intervention_planning.rs` | `intervention_planning.rs` |
| `latency_detection_deadline` | 3601 | `0a0f79531853d236fad266b1a17cdb954d7c74d6723ddbe067a8c43f43a9ca2c` | `LatencyEndpoints.lean` | `latency_endpoints.rs` | `latency_endpoints.rs` |
| `latency_endpoints` | 2792 | `400c967445262ff5ceb4a7271c1d761b51b57a4bf26232d3eb85e7a70f15d3f4` | `LatencyEndpoints.lean` | `latency_endpoints.rs` | `latency_endpoints.rs` |
| `query_obstruction_witness` | 2164 | `5a323d020cc8e5176b75d99666c8eab24ed59e75de857f22b2580f72597255b4` | `AdaptiveQueries.lean` | `adaptive_queries.rs` | `adaptive_queries.rs` |

`certified_guarded_transition_planner/results.json` is a linked sibling, not a nineteenth note. The target checks its link and file existence; it does not replay its contents.

## Partitions

| `CognitiveWarfare.Source` module | Notes | Existing owner |
|---|---:|---|
| `InterventionPlanning` | 11 | DER-10591 |
| `AdaptiveQueries` | 2 | DER-10575 |
| `LatencyEndpoints` | 2 | DER-10594 |
| `CertifiedGuardedTransitionPlanner` | 1 | DER-10588 |
| `FinitePrefixBudget` | 1 | DER-10590 |
| `ReportFibers` | 1 | DER-10595 |
| **6 modules** | **18** | |

| `code/rust/cognitive_warfare/` file | Notes |
|---|---:|
| `intervention_planning.rs` | 11 |
| `adaptive_queries.rs` | 2 |
| `latency_endpoints.rs` | 2 |
| `certified_guarded_transition_planner.rs` | 1 |
| `prefix_budget.rs` | 1 |
| `guarded_updates.rs` | 1 |
| **6 source files** | **18** |

| `code/rust/src/cognitive_warfare/tests/` file | Notes | Historical cases |
|---|---:|---:|
| `intervention_planning.rs` | 11 | 19 |
| `adaptive_queries.rs` | 2 | 8 |
| `latency_endpoints.rs` | 2 | 28 |
| `certified_guarded_transition_planner.rs` | 1 | 5 |
| `prefix_budget.rs` | 1 | 2 |
| `guarded_updates.rs` | 1 | 3 |
| **6 test files** | **18** | **65** |

## Finite statements and their terms

- **Budget and guard.** A list row is `(charge, next budget)`. If `next + charge ≤ current` on every row, then spend through any prefix plus the budget there is at most the initial budget. A guarded step keeps the current state when a proposal fails the decidable invariant. A guarded word preserves an initially satisfied invariant. The transactional preview uses a different rule: a failed proposal after a successful prefix returns the original state, not the state at the end of the prefix.
- **Time and error.** For natural counts, `E0 < m` and `0 < g` give `t ≤ (m - E0 - 1) / g ↔ E0 + g*t < m`. Equality with the margin is too late. With `E0 = 1`, `g = 2`, tick `6` fits margin `14` but not margin `13`. A supplied validity horizon still caps the operational deadline. For an unreset branch and `q ≤ Lb`, `E + q < Lb ↔ E < Lb - q`. These are statements about a supplied enclosure, not a measurement of elapsed time or error.
- **Fixed-world queries.** Agreement on every permitted binary query gives the same prediction at every allowed depth. If `value(y) - value(x) > T`, no such prediction belongs to both doubled intervals `[2v - T, 2v + T]`.
- **Changing beliefs.** A refusal set needs no valid leaf at any member and a reachable member after each permitted action. The bounded feasibility recurrence then fails on the set at every natural horizon. One-way abstraction lifting instead transfers success when leaf fit and permission transfer and abstract successors cover the concrete ones. Failure of an abstract search alone does not supply a concrete refusal set. The local lifting statement concerns action horizon, not cost optimality.

## Replay from the repository root

```powershell
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module CognitiveWarfare.Source.QueryInterventionNotes --verify-receipt dag/derivations/cw_migration/evidence/lean_receipts/query_intervention_notes_verification.json
$env:CARGO_INCREMENTAL = "0"; $env:CARGO_PROFILE_DEV_DEBUG = "0"
cargo test --offline --manifest-path code/rust/Cargo.toml -p inquiry-boundary --test m20_query_intervention_notes
```

## Claim hygiene

1. **Formal scope.** The Lean module concerns the declared manifest, natural-count arithmetic, finite words, binary queries, and the bounded belief recurrence. It does not inspect a checkout.
2. **Host scope.** The Rust test reads the pinned README bytes, checks lengths, SHA-256, headings, archived destinations, and ported file existence. Its negative controls distinguish a length failure, a digest failure, and an independently detected link failure. A matching file is not a check of every sentence in it.
3. **Historical scope.** The six cited suites were recorded as passing on 2026-11-17. Their 65 cases exercised implementation fixtures; they did not read these notes. `note_reference_not_check` expresses this evidence distinction with a reference-only log.
4. **Ownership and status.** The six module results stay with the owners in the table. The query budget stays at DER-152. Verification receipts are recorded in `dag/derivations/cw_migration/evidence/lean_receipts/query_intervention_notes_verification.json`.

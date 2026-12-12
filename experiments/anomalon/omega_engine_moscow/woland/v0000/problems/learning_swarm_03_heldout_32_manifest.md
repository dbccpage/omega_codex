FAMILY: learning_swarm
# Stage 9 Problem 3 (DER-14852): Frozen 32-obligation ready manifest and receipt-keeping swarm claim ledger contract

Freeze this text as `claim_v1` for Stage 9 Problem 3 (`DER-14852`, `SwarmClaimLedgerContract.lean`, `holds_on: ["S0_lean_core_host"]`). No file in `dag/` or `lean4/` is modified by a `swarm3` run.

## Frozen 32-Obligation Manifest Commitment (from `dag/next_owed.md`)

Canonical ID-list digests (LF `\n`-joined with trailing newline, UTF-8 without BOM):
- `adaptive_16_ids_sha256`: `d98f1e09d06e7bb8a07a183541cac53c595195cd0e1788242b504112054c29f3`
- `heldout_16_ids_sha256`: `3c4146c3940d2b1f692543d8d721476b4820108a71dfbc82ff277da6825f28dc`
- `manifest_32_ids_sha256` (`"ADAPTIVE_16\n" + adaptive + "HELDOUT_16\n" + heldout`): `82ab771c77db0236b865413a591765c6e318226acb1ac59aac554711e00083a7`

### Adaptive / Development Pool (16 ready obligations; 11 rungs/bands)

| # | ID | Group | Inputs | Do Not Stake | Holds On | Summary |
|---|---|---|---:|---|---|---|
| 1 | `OWE-20` | `R2` | 1 | false | `exchange_linear_forest_terms` | Two-occupant exchange matrix diagonally sign-rephasable iff every component is a path or isolated vertex |
| 2 | `OWE-44` | `R2` | 3 | false | `located_relation_terms` | Four implications into located reading Bl of the nine readings in core logic |
| 3 | `OWE-38` | `R3` | 1 | false | `split_colouring_domain_terms` | Clique-size lower bound on split count of a state of the carrying-map change system |
| 4 | `OWE-19` | `R4` | 2 | false | `at_most_n_probe_count_terms` | Probe acquisition count under an at-most-N-classes promise: `N(N-1)/2 + (n-N)(N-1)` |
| 5 | `OWE-59` | `R4` | 4 | true | `real_analysis_host_terms` | Shannon entropy and coding theorems require a real-number host (non-core-host control) |
| 6 | `OWE-47` | `R5` | 1 | false | `dyadic_integer_thread_selection_terms`, `integer_thread_discrete_topology_terms` | Integer threads on the dyadic dual: selecting `Z` in `Z_2` and discrete topology vs `U(1)` |
| 7 | `OWE-23` | `R6` | 1 | false | `stake_rule_readings_terms` | Readings of stake rules E2, E5, E6, E7, E9 and invariance under regime isomorphism |
| 8 | `OWE-21` | `R7` | 2 | false | `demand_decidability_terms` | Decision procedure for a stake demand at a rung regime over finitely many well-formed contexts |
| 9 | `OWE-27` | `R7` | 2 | false | `class_count_representative_length_terms` | Class count of a rung regime: equal length of any two representative lists |
| 10 | `OWE-52` | `R7` | 2 | true | `cook_levin_import` | Cook-Levin: SAT NP-completeness under Turing cost model (imported complexity control) |
| 11 | `OWE-58` | `B-GEO` | 2 | true | `phi1_coefficient_dichotomy` | Phi1 coefficient dichotomy: LP over Q vs open Z/p 2-complex hardness conjecture |
| 12 | `OWE-10301` | `B-PHYS` | 3 | false | `quarter_turn_invariance_terms` | Quarter-turn invariance of sector readout selecting square modulus under mixing |
| 13 | `OWE-11000` | `B-GOV` | 2 | false | `S0_lean_core_host` | Engine emits claims with terms and receipts and runs the DAG terms check before reporting |
| 14 | `OWE-11002` | `B-GOV` | 4 | false | `S0_lean_core_host` | Report descent as engine gate: refuse same-report differing-readout claims unless readout descends |
| 15 | `OWE-50` | `B-EXT` | 2 | true | `declared_regularity_constant_terms` | Declared regularity constants: bound on defect or remainder of an observable |
| 16 | `OWE-4378` | `B-INTAKE` | 1 | false | `recovered_claim_intake_2026_11_16` | Dependency list passing the BCNF checker passes the 3NF checker |

### Frozen Held-Out Evaluation Partition (16 ready obligations; all 12 rungs/bands)

| # | ID | Group | Inputs | Do Not Stake | Holds On | Summary |
|---|---|---|---:|---|---|---|
| 1 | `OWE-201` | `R1` | 6 | true | `S0_lean_core_host` | Host-wide two-ness outside the three comparison classes of DER-401 |
| 2 | `OWE-200` | `R2` | 4 | true | `S0_lean_core_host` | Host status of pricing principles (excluded middle, Boolean comprehension, unique choice) |
| 3 | `OWE-36` | `R3` | 2 | false | `undone_excluded_middle_terms` | Totality of three-outcome leftover classification after identification or removal |
| 4 | `OWE-43` | `R4` | 1 | false | `de_bruijn_window_sequence_terms` | Matching construction one below colour-window capacity threshold across alphabet size and radius |
| 5 | `OWE-49` | `R5` | 4 | false | `primitive_dyadic_root_tower_terms` | Scalar ring containing an exact order-2^n root of unity for every n |
| 6 | `OWE-28` | `R6` | 3 | false | `holonomy_root_choice_terms` | Holonomy criterion for natural sections without the constant-roots hypothesis (choice-priced) |
| 7 | `OWE-350` | `R6` | 2 | true | `univalent_identity_host_terms` | Untruncated univalence for finite presentations in a non-UIP univalent host |
| 8 | `OWE-51` | `R7` | 4 | true | `tm_cost_model_laws`, `standard_complexity_class_equivalence`, `p_versus_np_open_question` | P versus NP relative to a Turing cost model: open Clay control |
| 9 | `OWE-53` | `R7` | 1 | true | `karp_np_completeness` | q-colouring (q >= 3) and MAX-CUT NP-completeness (imported complexity control) |
| 10 | `OWE-119` | `R7` | 2 | true | `presentation_family_search_hardness_open_question` | Hardness of search over a family of presentations against the unpresented problem: open |
| 11 | `OWE-09` | `B-GEO` | 5 | false | `canonical_admissibility_pricing_functional_terms` | Cross-orbit positive cochain weight ratio selection on non-transitive quotients (OQ-07 / RT-11) |
| 12 | `OWE-61` | `B-PHYS` | 1 | true | `complex_matrix_host_terms` | Noisy-history trace-distance contraction and qubit Bloch decay require complex matrices |
| 13 | `OWE-10309` | `B-PHYS` | 1 | true | `physical_unit_identification_terms` | Identifying readout unit with a physical probability scale or hbar |
| 14 | `OWE-121` | `B-GOV` | 1 | false | `accountability_operational_binding_terms` | Operational and institutional accountability layer (stale evidence, authority, sensor dependence) |
| 15 | `OWE-204` | `B-EXT` | 3 | true | `real_analysis_host_terms` | LGGR F3: real-host and mean-value existence obligation |
| 16 | `OWE-3009` | `B-INTAKE` | 1 | false | `recovered_claim_intake_2026_11_16` | Discrete path interpolation: any multi-hole separating context yields a single-hole separating context |

## Claim LS3 (`SwarmClaimLedgerContract`, `DER-14852`)

Establish in Lean 4.33.0 core (`#print axioms` within `{propext, Quot.sound}`, importing `Reasoning.ClaimTerms` and `WitnessedDifference.EngineReasoningGates`):
1. **Local receipt gate:** Promoting any `SwarmClaimNode` status to `DerivedWithLocalReceipt` requires a valid matching `LocalCheckerReceipt` with non-empty terms and digest match (`claims_raised_without_local_check_zero`).
2. **Mandatory total accounting & no silence:** Every batch item resolves to either `Closed` (with verified local checker receipt) or `Abstained` (`AbstentionReceipt` tagged strictly `VerifiedRefutation` or `Exhaustion`); `Exhaustion` never upgrades to `VerifiedRefutation`, and `closed + abstained = total` across every valid run.
3. **Frozen held-out non-leakage & cost accounting:** `HeldOutDisjoint` rejects any adaptive pool state referencing a held-out ID and ensures integer microdollar cost totals and `microdollars_per_closed` (when `closed > 0`) remain checked and non-negative.
4. **Woland checker separation:** `evalWolandCrossGate` refuses `omegaChecker = wolandChecker`, preserving independent second-engine audit and zero cross-rung term bleed onto `R1..R7`.

## Deliverable

One exact finite/core statement and its terms; standalone integer-only `checked_*` Rust test file replaying all 32 items and all refusal gates; standalone core-only Lean 4.33.0 file naming all selected declarations in `lean_theorems`; a `statement500` summary; and one required JSON record block.

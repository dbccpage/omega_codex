# Map: H3V7N5QF `code/` from xry through tenth

Source pin: `dbccpage/H3V7N5QF` at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Clone (read-only): `C:\Users\a343o\AppData\Local\Temp\H3V7N5QF-e38945d`.
Omega read: `C:\Users\a343o\source\repos\omega_codex`. Nothing in either tree was modified. No clone, download, `lake`, or `cargo`.

Scope is the ten seed packages plus the top-level generators named below. `code/eleventh` and later, and their `generate_` / `lean_report_` wrappers, are not mapped.

A prior ledger row or wave line is not treated as a witness. A row is carried or partial only when an Omega Lean theorem or Rust check was opened and states the same finite result. DAG ids are recorded only when the id was found in `dag/derivation_dag.json` or in the opened file header.

## Counts of modules

| Group | Python files |
| --- | ---: |
| `code/xry` | 11 |
| `code/second` | 11 |
| `code/third` | 11 |
| `code/fourth` | 12 |
| `code/fifth` | 12 |
| `code/sixth` | 12 |
| `code/seventh` | 12 |
| `code/eighth` | 12 |
| `code/ninth` | 12 |
| `code/tenth` | 12 |
| Package subtotal | 117 |
| Top-level `generate.py`, `generate_{second,third,fourth,fifth,sixth,seventh,eighth,ninth,tenth}.py` | 10 |
| Top-level `lean_report.py`, `lean_report_{second,third,fourth,fifth,sixth,seventh,eighth,ninth,tenth}.py` | 10 |
| Total in scope | 137 |

Status rollup of those 137 rows:

| Status | Rows |
| --- | ---: |
| reference-only | 63 |
| do-not-import | 1 |
| partial | 31 |
| absent | 42 |
| carried | 0 |

No module is carried. The opened Lean theorems restate criteria (obstruction, containment, size minima, bare undo). They do not rerun the seed censuses. The two opened Rust censuses cover a smaller or different class than the legacy evidence, so those rows stay partial and the scripts stay deletion blockers.

Deletion blockers: 73 (every partial or absent census or decision procedure). Generators and re-exports are not blockers: their outputs are already under the clone's `evidence/` or `lean4/`, or they define no procedure of their own.

## How to read a row

- **status**: `carried` would mean an opened Rust check or Lean theorem states the same finite result. `partial` means an opened witness covers one direction, one carrier, or a smaller bound. `absent` means no such witness was opened. `reference-only` means a generator or a re-export. `do-not-import` means a coverage gate, not a mathematical check.
- **destination**: `lean4` when the Python criterion is the shape of a theorem already reconstructed, and the unwitnessed part is the bounded comparison. `rust` when an opened Rust check is the reconstruction of that check and is still short of the legacy bound. `archive-bytes` when the census or search has no witness and the script has to survive. `none` when the file only emits `evidence/` or `lean4/` output that is already in the clone, or adds no procedure.
- **deletion blocker**: `yes` when that file's census or decision procedure has no Omega witness of the same finite result. `no` for generators whose output is already present, for re-exports, and for the coverage gate.

## Table

### `code/xry` (first seed: one relation, four changes, obstruction and answers)

| source path | what it computes | status | omega witness opened | DAG ids | destination | deletion blocker |
| --- | --- | --- | --- | --- | --- | --- |
| `code/xry/__init__.py` | Package index. No census. | reference-only | none | none | none | no |
| `code/xry/__main__.py` | Driver that regenerates `evidence/` and checks the run flags. Output is present (`evidence/summary.json`, `evidence/MANIFEST.sha256`). | reference-only | none | none | none | no |
| `code/xry/state.py` | Named one-relation states, rewriting, and the canonical representative up to sameness (anchored or free). | absent | `ObstructionReadings.lean` has listed terms, pairs, and names (`St`). It does not decide the rewriting orbit. | DER-95 | archive-bytes | yes |
| `code/xry/changes.py` | Enumerates the four changes, the loop obstruction, identification, and the answers to an obstructed change. | partial | `IdentificationObstruction.lean`: `image_loop_iff`, `identification_obstructed_iff` (legal merge loops iff the pair is asserted either way). `ObstructionReadings.lean`: `Step17` and M1/M2. The answer lists and `one_term_builds` are not those theorems. | DER-87, DER-95 | archive-bytes | yes |
| `code/xry/cost.py` | Closed form: fewest changes = size minus the given size plus twice the destroyed givens; free sameness takes the least placement. | partial | `ObstructionReadings.lean`: `costA` / `costB` and `cost_lower_bound_A` / `cost_lower_bound_B` (lower bound on unobstructed runs from the two givens). Equality for every legal target is not the theorem. | DER-95, OWE-41 | archive-bytes | yes |
| `code/xry/explore.py` | Breadth-first exploration by rounds inside a term bound, frontier export, and the check that every answer is a sequence of unobstructed changes. | absent | none. DER-95 does not enumerate this exploration. | none | archive-bytes | yes |
| `code/xry/follows.py` | For each candidate statement, the earliest explored result that satisfies it and the earliest that violates it. | absent | none | none | archive-bytes | yes |
| `code/xry/orbits.py` | Burnside count of legal states up to sameness, by number of assertions, independent of the exploration. The completeness certificate is agreement with `explore`. | absent | Searched `lean4/` and `code/rust` for the legacy term counts. The only `9608` hit opened is an unrelated quartic total in `docs/one_way_of_seeing/seam_slices.md`, not this census. | none | archive-bytes | yes |
| `code/xry/evidence.py` | Writes `evidence/` (results, rounds, follows, frontier, counts, manifest). Files are present, including `evidence/lean_axioms.txt` and `evidence/MANIFEST.sha256`. | reference-only | none as a witness of the counts | none | none | no |
| `code/xry/leanreport.py` | Runs the legacy `lake` build and records `#print axioms` into `evidence/lean_axioms.txt` (file present; first lines read). | reference-only | none | none | none | no |
| `code/xry/gate.py` | Line and branch coverage gate over a coverage report. Not a census of states. | do-not-import | none | none | none | no |

### `code/second` (three changes: no removal; carrying maps)

| source path | what it computes | status | omega witness opened | DAG ids | destination | deletion blocker |
| --- | --- | --- | --- | --- | --- | --- |
| `code/second/__init__.py` | Package index. | reference-only | none | none | none | no |
| `code/second/__main__.py` | Regenerates `evidence/second/`. Output present. | reference-only | none | none | none | no |
| `code/second/changes.py` | Three changes (identify, add term, add assertion), the same obstruction test, and the claim that removal is not an available answer. | partial | `CarryingMapObstruction.lean`: `Step3`, `Step3.ne_remove`, `removal_answer_unreachable`. The enumerator is not rerun. | DER-147 | archive-bytes | yes |
| `code/second/cost.py` | On a result that still contains the given, fewest changes = size difference; destroyed givens are zero; otherwise unreachable. Free sameness tries placements. | absent | DER-149 `exact_length` is the additions-only third/fourth length, a different change system. DER-147 does not state this cost. | none | archive-bytes | yes |
| `code/second/explore.py` | Round-by-round exploration and the answer check, without removal. | absent | none | none | archive-bytes | yes |
| `code/second/follows.py` | Does-not-follow witnesses inside the second exploration, plus a two-term statement. | absent | none | none | archive-bytes | yes |
| `code/second/invariants.py` | Backtracking search for the fewest split classes (no related pair inside a class), checked monotone on explored changes. | partial | `CarryingMapObstruction.lean`: `split_mono`, `least_split_mono` (the number never falls; no search). `carrying_map.rs` labels the terms that occur; it does not replay `evidence/second`. | DER-147 | archive-bytes | yes |
| `code/second/orbits.py` | Restricts the first seed's orbit counts to states that contain the given. | absent | none | none | archive-bytes | yes |
| `code/second/reach.py` | Carrying-map decision by backtracking, and breadth-first reachability inside a bound. The evidence compares them on pairs of results. | partial | `CarryingMapObstruction.lean`: `Step3.carries`, `Reach.carries` (only the "sequence implies a carrying map" direction). The converse and the pair census are not stated. | DER-147 | archive-bytes | yes |
| `code/second/evidence.py` | Writes `evidence/second/`, including the pair comparison and `lean_axioms.txt` (present). | reference-only | none | none | none | no |
| `code/second/leanreport.py` | Axiom report for `lean4/Second`. Output `evidence/second/lean_axioms.txt` present. | reference-only | none | none | none | no |

### `code/third` (additions only; reachability is containment)

| source path | what it computes | status | omega witness opened | DAG ids | destination | deletion blocker |
| --- | --- | --- | --- | --- | --- | --- |
| `code/third/__init__.py` | Package index. | reference-only | none | none | none | no |
| `code/third/__main__.py` | Regenerates `evidence/third/`. Output present. | reference-only | none | none | none | no |
| `code/third/changes.py` | Two changes (add a term, add an assertion) and the answer lists on that set. | partial | `AdditiveReachContainment.lean`: `Step` adds a term or a new assertion inside the bound. Answers and the bra/free enumeration are not the theorem. | DER-149 | archive-bytes | yes |
| `code/third/cost.py` | Re-exports `second.cost`. The docstring says the third seed re-proves length = size difference. This file does not compute a new number. | reference-only | The re-proved statement is `exact_length` in `AdditiveReachContainment.lean` (opened). The free-placement search stays in `second/cost.py`. | DER-149 | none | no |
| `code/third/explore.py` | Breadth-first additions, sequence counts per result, answer check. | partial | `additive_reach_containment.rs`: `reach_exact` enumerates step sequences of one length on a grid of side 6. It does not reproduce `evidence/third` (bra, free sameness, the legacy bounds). | DER-149 | rust | yes |
| `code/third/follows.py` | Re-exports `second.follows` and says the verdicts are recomputed by the third evidence run. No new statement. | reference-only | none | none | none | no |
| `code/third/invariants.py` | `never_decreases`: a later state does not have fewer terms-plus-assertions. | partial | `AdditiveReachContainment.lean`: `step_size` (one step raises size by exactly one) and `reach_size`. The explored-pair scan is not rerun. | DER-149 | lean4 | yes |
| `code/third/orbits.py` | Re-exports `second.orbits`. The count is the second seed's. | reference-only | none | none | none | no |
| `code/third/reach.py` | Containment and embedding search, plus breadth-first reachability. Evidence compares them on pairs, and counts pairs the second reaches and the third does not. | partial | `AdditiveReachContainment.lean`: `reach_iff_contains`, `exact_length`, `reach_antisymm`. No bra beginning, and the name clauses of the legacy well-formedness are dropped (header, opened). The pair census is not a theorem. | DER-149 | lean4 | yes |
| `code/third/evidence.py` | Writes `evidence/third/`. `lean_axioms.txt` present. | reference-only | none | none | none | no |
| `code/third/leanreport.py` | Axiom report. Output present. | reference-only | none | none | none | no |

### `code/fourth` (multiplicities; additions only)

| source path | what it computes | status | omega witness opened | DAG ids | destination | deletion blocker |
| --- | --- | --- | --- | --- | --- | --- |
| `code/fourth/__init__.py` | Package index. | reference-only | none | none | none | no |
| `code/fourth/__main__.py` | Regenerates `evidence/fourth/`. Output present, including the round-100 two-term runs named in the manifest. | reference-only | none | none | none | no |
| `code/fourth/state.py` | Counted state (multiplicity per ordered pair), rewriting, canonical form, and the map to the uncounted support. | absent | `AdditiveReachContainment.lean` `MSt` is a multiplicity table on a finite grid, not this canonicalizer. | DER-149 | archive-bytes | yes |
| `code/fourth/changes.py` | Add a term or raise one multiplicity; obstruction; image under a rewriting; one-term builds. | partial | `AdditiveReachContainment.lean`: `Step4` raises one multiplicity or adds a term (`step4_size`). The answer enumerator is not the theorem. | DER-149 | archive-bytes | yes |
| `code/fourth/cost.py` | Fewest changes = size difference, and every reaching sequence has that length. Free sameness minimizes over placements. | partial | `exact_length4`, `reach4_iff_contains`. No free-name or bra placement. | DER-149 | lean4 | yes |
| `code/fourth/explore.py` | Bounded exploration, sequence counts, answer check. Evidence also checks a two-term binomial identity. | partial | `additive_reach_containment.rs` decides `Reach4` on the grid. It does not count rounds to 100 or the binomial. | DER-149 | rust | yes |
| `code/fourth/follows.py` | Does-not-follow search for multiplicity statements (nothing twice, both ways equal, and lifts of earlier statements). | absent | none | none | archive-bytes | yes |
| `code/fourth/invariants.py` | Split-class count, and the test that terms, multiplicities, and size do not fall. | partial | `step4_size` and `reach4_mult_le` (multiplicities never fall along a counted run). The split search is the second seed's, not restated for this enumerator. | DER-149 | archive-bytes | yes |
| `code/fourth/orbits.py` | Orbit count of counted states by total multiplicity (`1/(1-x^L)` per pair cycle), anchored and free, and the two-term layer counts. | absent | `two_relation_counts.rs` is the ninth seed's two-relation form, not this one-relation multiplicity census. | none | archive-bytes | yes |
| `code/fourth/reach.py` | Counted containment and embedding search versus breadth-first search. | partial | `reach4_iff_contains`, `exact_length4`, `contains4_iff_contains`, `reach4_iff_reach` (simple states only; `not_simple_length_differs` is the negative fixture). The legacy pair table is not the theorem. | DER-149 | lean4 | yes |
| `code/fourth/evidence.py` | Writes `evidence/fourth/`. `lean_axioms.txt` present. | reference-only | none | none | none | no |
| `code/fourth/leanreport.py` | Axiom report. Output present. | reference-only | none | none | none | no |

### `code/fifth` (four changes on counted states; loops still forbidden)

| source path | what it computes | status | omega witness opened | DAG ids | destination | deletion blocker |
| --- | --- | --- | --- | --- | --- | --- |
| `code/fifth/__init__.py` | Package index. | reference-only | none | none | none | no |
| `code/fifth/__main__.py` | Regenerates `evidence/fifth/`. Output present. | reference-only | none | none | none | no |
| `code/fifth/state.py` | Reuses the fourth counted state and adds removal and identification on it, including the identification map of writings. | absent | No fifth-seed carrier was found under `lean4/WitnessedDifference`. | none | archive-bytes | yes |
| `code/fifth/changes.py` | Four changes; identification and removal can lower multiplicity; obstruction still forbids a loop. | absent | DER-95 `Step17` allows loops and is the seventeenth reading, not this seed. | none | archive-bytes | yes |
| `code/fifth/cost.py` | Fewest changes = size minus the given size plus twice the destroyed givens, with multiplicity. `raises_by_one` classifies which changes raise that cost by one. | absent | DER-95 states a destroyed-given lower bound without multiplicity. The equality and the raise rule are not that bound. | OWE-41 is the seventeenth attainment gap, not this rule | archive-bytes | yes |
| `code/fifth/explore.py` | Exploration with obstructed changes refused, and the comparison of rounds with the orbit count by (terms, total, destroyed givens). | absent | none | none | archive-bytes | yes |
| `code/fifth/follows.py` | Does-not-follow witnesses on the fifth exploration. | absent | none | none | archive-bytes | yes |
| `code/fifth/invariants.py` | Cost rises by at most one; names that are one term stay one term. The fourth's non-decrease tests are kept so the failures can be counted. | absent | none for this carrier | none | archive-bytes | yes |
| `code/fifth/orbits.py` | Orbit count of legal counted states by total multiplicity and by destroyed givens; layer counts from the cost formula. | absent | none | none | archive-bytes | yes |
| `code/fifth/reach.py` | Criterion: if the start's names are one term, the target's are one term (anchored); always (free). Graph search on the explored results checks it. Containment remains sufficient and is no longer necessary. | absent | none. DER-149 containment is the fourth criterion, which this file says does not survive. | none | archive-bytes | yes |
| `code/fifth/evidence.py` | Writes `evidence/fifth/`. `lean_axioms.txt` present. | reference-only | none | none | none | no |
| `code/fifth/leanreport.py` | Axiom report. Output present. | reference-only | none | none | none | no |

### `code/sixth` (loops allowed; every attempt is performed)

| source path | what it computes | status | omega witness opened | DAG ids | destination | deletion blocker |
| --- | --- | --- | --- | --- | --- | --- |
| `code/sixth/__init__.py` | Package index. | reference-only | none | none | none | no |
| `code/sixth/__main__.py` | Regenerates `evidence/sixth/`. Output present. | reference-only | none | none | none | no |
| `code/sixth/state.py` | The fifth counted state, now treating a loop as an ordinary pair, plus canonical form. | absent | none | none | archive-bytes | yes |
| `code/sixth/changes.py` | The fifth's four changes with nothing refused. | absent | none | none | archive-bytes | yes |
| `code/sixth/cost.py` | Destroyed-given count that, after merging the names, subtracts the loop multiplicity at the merged term. Free sameness takes the least of the apart form and the merged form. | absent | none. The eighth owed statement (OWE-42) uses this loss on an `r` part; it is not a witness. | OWE-42 (open; not a witness) | archive-bytes | yes |
| `code/sixth/explore.py` | Exploration with every attempt performed, and the comparison against the orbit count. | absent | none | none | archive-bytes | yes |
| `code/sixth/follows.py` | Does-not-follow witnesses, now including loops. | absent | none | none | archive-bytes | yes |
| `code/sixth/invariants.py` | Cost rises by at most one; merged names stay merged. Records where the fifth's "no loop" and the fourth's non-decrease fail. | absent | none | none | archive-bytes | yes |
| `code/sixth/orbits.py` | Orbit count on all `n²` ordered pairs (diagonal cycles included), by destroyed givens, with a cap on loop multiplicity. The zero cap is the fifth count. | absent | none | none | archive-bytes | yes |
| `code/sixth/reach.py` | Same names criterion as the fifth, without a legality filter, checked by the reach graph. Compared with the fifth criterion on the fifth's results. | absent | none | none | archive-bytes | yes |
| `code/sixth/evidence.py` | Writes `evidence/sixth/`. `lean_axioms.txt` present. | reference-only | none | none | none | no |
| `code/sixth/leanreport.py` | Axiom report. Output present. | reference-only | none | none | none | no |

### `code/seventh` (nothing given; one relation; empty start)

| source path | what it computes | status | omega witness opened | DAG ids | destination | deletion blocker |
| --- | --- | --- | --- | --- | --- | --- |
| `code/seventh/__init__.py` | Package index. | reference-only | none | none | none | no |
| `code/seventh/__main__.py` | Regenerates `evidence/seventh/`. Output present. | reference-only | none | none | none | no |
| `code/seventh/state.py` | Counted state with names omitted, including the empty state, and canonical form under any rewriting. | absent | The ninth carrier `St` in `PairExcessCost.lean` is two relations. It is not this one-relation state. | none | archive-bytes | yes |
| `code/seventh/changes.py` | Four changes from a state that may be empty. The only change from empty is adding a term. | partial | `PairExcessCost.lean`: `first_change_adds_term` (opened at line 1016). The rest of the enumerator is not that theorem. | DER-88 | archive-bytes | yes |
| `code/seventh/cost.py` | Fewest changes from empty equals the size. Every shortest sequence is additions. Also evaluates the sixth formula, which the docstring says does not survive (the empty-of-assertions one-term state). | partial | `TwoRelationChangeCost.lean`: `part_fewest_changes` (minimum on the single-relation restriction of the ninth carrier) and `fewest_changes_size`. Not the sixth-formula comparison, and not this seed's own state. | DER-99 | lean4 | yes |
| `code/seventh/explore.py` | Exploration from empty and the check that the round equals the size. | absent | `change_cost.rs` searches the two-relation system, not this one-relation census. | none | archive-bytes | yes |
| `code/seventh/follows.py` | Does-not-follow search. Named statements are dropped. | absent | none | none | archive-bytes | yes |
| `code/seventh/invariants.py` | Size moves by exactly one; a state with a term stays with a term. Counts which earlier non-decrease claims fail. | partial | `TwoRelationChangeCost.lean`: `step_parity` (every change flips size parity) on the two-relation carrier. The failure census is not restated. | DER-99 | lean4 | yes |
| `code/seventh/orbits.py` | Orbit count of one-relation counted states from empty, the two-term closed form, and layer counts by size. | absent | none. The rust two-relation counter is the ninth count. | none | archive-bytes | yes |
| `code/seventh/reach.py` | A target is reachable iff it has a term or the start is empty. Graph search checks the criterion. | partial | `PairExcessCost.lean`: `reach_criterion` (opened at line 990) is this biconditional on the two-relation carrier. `result_iff` is the from-empty half. The graph comparison on the seventh exploration is not the theorem. | DER-88, DER-99 | lean4 | yes |
| `code/seventh/evidence.py` | Writes `evidence/seventh/`. `lean_axioms.txt` present. | reference-only | none | none | none | no |
| `code/seventh/leanreport.py` | Axiom report. Output present. | reference-only | none | none | none | no |

### `code/eighth` (two relations, names and a given pair still in `r`)

| source path | what it computes | status | omega witness opened | DAG ids | destination | deletion blocker |
| --- | --- | --- | --- | --- | --- | --- |
| `code/eighth/__init__.py` | Package index. | reference-only | none | none | none | no |
| `code/eighth/__main__.py` | Regenerates `evidence/eighth/`. Output present. | reference-only | none | none | none | no |
| `code/eighth/state.py` | Two multiplicity tables on the same terms and names, and canonical form. | absent | OWE-42 names this carrier and does not construct it. | OWE-42 | archive-bytes | yes |
| `code/eighth/changes.py` | The sixth's four changes, applied in either relation. | absent | none | none | archive-bytes | yes |
| `code/eighth/cost.py` | Cost = sixth cost of the `r` part plus the `s` total. | absent | `TwoRelationChangeCost.lean` header (opened): the named eighth statements `costA8_eq` and `reach8_iff_r` are left out. `cost_adds_up` is the nothing-given form. | OWE-42 | archive-bytes | yes |
| `code/eighth/explore.py` | Exploration of the two-relation named system and the round-versus-cost check. | absent | none | none | archive-bytes | yes |
| `code/eighth/follows.py` | Does-not-follow witnesses on each part and on the joint state. | absent | none | none | archive-bytes | yes |
| `code/eighth/invariants.py` | The `r`-part cost plus the `s` total rises by at most one; merged names stay merged. Counts decreases per relation. | absent | none | none | archive-bytes | yes |
| `code/eighth/orbits.py` | Joint orbit count (each pair cycle contributes once for `r` and once for `s`), split by the `r` part's destroyed givens. Records that the count for `n ≥ 2` is not the product of the one-relation counts. | absent | `two_relation_counts.rs` compares a two-relation count with the product, but from nothing given (the ninth count), not with named destroyed givens. | none | archive-bytes | yes |
| `code/eighth/reach.py` | Reachability is the sixth criterion on the `r` parts; the `s` part adds nothing. | absent | Same gap as the cost: OWE-42 item (2), not a theorem. | OWE-42 | archive-bytes | yes |
| `code/eighth/evidence.py` | Writes `evidence/eighth/`. `lean_axioms.txt` present. | reference-only | none | none | none | no |
| `code/eighth/leanreport.py` | Axiom report. Output present. | reference-only | none | none | none | no |

### `code/ninth` (two relations, nothing given)

| source path | what it computes | status | omega witness opened | DAG ids | destination | deletion blocker |
| --- | --- | --- | --- | --- | --- | --- |
| `code/ninth/__init__.py` | Package index. | reference-only | none | none | none | no |
| `code/ninth/__main__.py` | Regenerates `evidence/ninth/`. Output present. | reference-only | none | none | none | no |
| `code/ninth/state.py` | Two-relation state without names, empty state included, canonical under a joint rewriting. | partial | `two_relation_counts.rs` `joint_min` picks the least pair of tables over `n!` permutations, for `n ≤ 3` and total `≤ 6`. `PairExcessCost.lean` `Same` is list rearrangement plus excess, not this canonicalizer for every state. | DER-88. No DAG id for the rust census (searched `derivation_dag.json`; the id is absent). | rust | yes |
| `code/ninth/changes.py` | Four changes on either relation. From empty, only adding a term. | partial | `first_change_adds_term`; `Step` in `PairExcessCost.lean` (add term, add atom, remove, identify, sum reading). The multiplicity-table enumerator is not rerun. | DER-88 | lean4 | yes |
| `code/ninth/cost.py` | Fewest changes from empty equals the size. The size is either part's seventh cost plus the other relation's total, and is not the sum of the two part costs. A change raises the cost by one iff it is an addition. | partial | `fewest_changes_size`, `cost_adds_up`, `cost_not_sum_of_parts` (the one-term fixture `one_term_costs_not_sum`), `shortest_are_additions`. `change_cost.rs` checks the same minima by breadth-first search inside its own bound. The eighth-formula comparison `cost_eighth` is not a theorem. | DER-99, DER-88 | lean4 | yes |
| `code/ninth/explore.py` | Exploration from empty, shortest-sequence counts, and agreement of rounds with the orbit count by (terms, total). | absent | `change_cost.rs` searches for minima, not for the orbit-versus-exploration certificate. `two_relation_counts.rs` counts shortest sequences only for one-term states with `p+q ≤ 3`. | none | archive-bytes | yes |
| `code/ninth/follows.py` | Does-not-follow search on each relation and on the joint state. | absent | none | none | archive-bytes | yes |
| `code/ninth/invariants.py` | Size moves by exactly one; having a term is irreversible. Counts which earlier monotone claims fail. | partial | `step_parity`, `reach_parity`, and `empty_never_returned`. The failure counts are not restated. | DER-99, DER-88 | lean4 | yes |
| `code/ninth/orbits.py` | Joint Burnside count, the product gap for `n ≥ 2`, the two-term closed form, agreeing-relation counts, and `C(p+q, p)` shortest sequences to a one-term state. | partial | `two_relation_counts.rs` (opened): canonical representatives versus Burnside for `n ≤ 3`, total `≤ 6`; closed form versus brute force for rounds `r ≤ 8` with at most two terms; binomial versus path count for `p+q ≤ 3`. The file says a pass does not go past those bounds. The legacy evidence bound is larger (the rust header cites `evidence/ninth/counts.csv` as the source of the numbers, and does not claim the full file). The exploration-agreement certificate is not this check. | none for the census. DER-88 and DER-99 state costs, not these counts (the rust header says so). | rust | yes |
| `code/ninth/reach.py` | Reachable iff the target has a term or the start is empty, checked by the reach graph of an exploration. | partial | `reach_criterion` and `result_iff`, as above. `reachable_by_search` and `reach_graph` are not those theorems. | DER-88, DER-99 | lean4 | yes |
| `code/ninth/evidence.py` | Writes `evidence/ninth/`. `lean_axioms.txt` present. | reference-only | none | none | none | no |
| `code/ninth/leanreport.py` | Axiom report. Output present. | reference-only | none | none | none | no |

### `code/tenth` (ninth changes, plus a leftover outcome)

| source path | what it computes | status | omega witness opened | DAG ids | destination | deletion blocker |
| --- | --- | --- | --- | --- | --- | --- |
| `code/tenth/__init__.py` | Package index. | reference-only | none | none | none | no |
| `code/tenth/__main__.py` | Regenerates `evidence/tenth/`. Output present (`summary.json`, `tagged.json`, `lean_axioms.txt`). | reference-only | none | none | none | no |
| `code/tenth/state.py` | The ninth state (chosen reading: leftover is not a field) and the unchosen tagged pair (state plus incoming leftover). | partial | `IdentificationUndo.lean` uses `St` and does not tag results. The header says restoration by two or more changes is not stated. | DER-146 | archive-bytes | yes |
| `code/tenth/changes.py` | The ninth's four changes, each classified as nothing left, clearable, or uncleared. A removal's leftover is not cleared by the other relation. | partial | `addition_nothing_left`, `removal_clearable`, `identify_clearable_iff`, `identify_uncleared_iff`. Totality of the classification as a function is explicitly not stated (header). | DER-146 | lean4 | yes |
| `code/tenth/leftover.py` | The three outcomes. An identification is clearable when one later change restores the start up to writing. | partial | `undone_identify_iff_bare` is the criterion. The search `restores_in_one` is the other path of the rust census, on a different class of states (next row). | DER-146 | lean4 | yes |
| `code/tenth/invariants.py` | `bare_criterion` from the start state alone, compared with the search, on performed changes. | partial | `undone_identify_iff_bare` (both directions). `check_identification_undo_census.rs`: search versus bare criterion on every state with `n ≤ 4` and at most 3 assertions (8051 states, 86850 ordered pairs, 0 disagreements). The header says this class is not the legacy reached-from-empty evidence, and those counts are not reproduced. | DER-146, DER-172 | rust | yes |
| `code/tenth/cost.py` | Chosen reading: cost is the ninth size. Unchosen tagged reading: `tagged_cost` is the tagged depth, which can exceed the size. | partial | The size half is `fewest_changes_size`. The tagged depth is not stated. `IdentificationUndo.lean` line 88 (opened in the header): restoration by two or more changes is not stated. | DER-99, DER-146 | archive-bytes | yes |
| `code/tenth/explore.py` | The ninth exploration with a leftover on every attempt, plus a separate tagged exploration. | partial | DER-172 counts leftover outcomes on all small states, not on this exploration, and not on the tagged reading. | DER-172 | archive-bytes | yes |
| `code/tenth/follows.py` | The ninth state verdicts, plus does-not-follow witnesses for statements about the leftover of a change. | absent | none for the leftover statements | none | archive-bytes | yes |
| `code/tenth/reach.py` | Chosen reading: the ninth criterion. Unchosen reading: `tagged_reachable` on the tagged graph. | partial | `reach_criterion` for the untagged half. Tagged reachability was not found. | DER-88 | archive-bytes | yes |
| `code/tenth/evidence.py` | Writes `evidence/tenth/`. `lean_axioms.txt` and `tagged.json` present. | reference-only | none | none | none | no |
| `code/tenth/leanreport.py` | Axiom report. Output present. | reference-only | none | none | none | no |

### Top-level generators

Each `generate*.py` in this table is a one-line wrapper of `python -m <seed>`. Each `lean_report*.py` is a one-line wrapper of `python -m <seed>.leanreport`. Both were read at the docstring. The emitted trees are in the clone: `evidence/` and `evidence/{second,third,fourth,fifth,sixth,seventh,eighth,ninth,tenth}/` (manifests and `lean_axioms.txt` opened for each), and `lean4/{H3V7N5QF,Second,Third,Fourth,Fifth,Sixth,Seventh,Eighth,Ninth,Tenth}/`. They are reference-only. Destination `none`. Deletion blocker `no`. No DAG id.

| source path | what it computes |
| --- | --- |
| `code/generate.py` | Wrapper of `xry`. Writes the first-seed `evidence/`. |
| `code/generate_second.py` | Wrapper of `second`. |
| `code/generate_third.py` | Wrapper of `third`. |
| `code/generate_fourth.py` | Wrapper of `fourth`. |
| `code/generate_fifth.py` | Wrapper of `fifth`. |
| `code/generate_sixth.py` | Wrapper of `sixth`. |
| `code/generate_seventh.py` | Wrapper of `seventh`. |
| `code/generate_eighth.py` | Wrapper of `eighth`. |
| `code/generate_ninth.py` | Wrapper of `ninth`. |
| `code/generate_tenth.py` | Wrapper of `tenth`. |
| `code/lean_report.py` | Wrapper of `xry.leanreport`. |
| `code/lean_report_second.py` | Wrapper of `second.leanreport`. |
| `code/lean_report_third.py` | Wrapper of `third.leanreport`. |
| `code/lean_report_fourth.py` | Wrapper of `fourth.leanreport`. |
| `code/lean_report_fifth.py` | Wrapper of `fifth.leanreport`. |
| `code/lean_report_sixth.py` | Wrapper of `sixth.leanreport`. |
| `code/lean_report_seventh.py` | Wrapper of `seventh.leanreport`. |
| `code/lean_report_eighth.py` | Wrapper of `eighth.leanreport`. |
| `code/lean_report_ninth.py` | Wrapper of `ninth.leanreport`. |
| `code/lean_report_tenth.py` | Wrapper of `tenth.leanreport`. |

## Finite checks with no Rust or Lean witness

These are the censuses and decision procedures whose same finite result was not found in an opened Omega check. Partial rows are listed where the opened witness is a different carrier, one direction, or a smaller bound.

1. **First-seed orbit census and exploration agreement** (`xry/orbits.py`, `xry/explore.py`). Legal states up to sameness, and equality of that count with the bounded exploration. Not in DER-87 or DER-95.
2. **First-seed cost equality** (`xry/cost.py`). The destroyed-given formula against explored rounds. DER-95 has a lower bound only. OWE-41 is attainment for the seventeenth reading, and the opened OWE-41 text says the givenA wording is refuted on listings by DER-503. That is not this census.
3. **Answer completeness and does-not-follow tables** for xry, second, fourth, fifth, sixth, seventh, eighth, ninth, and the tenth leftover statements (`follows.py`, and `check_answers` in each `explore.py`). No opened theorem lists those witnesses.
4. **Second-seed carrying-map converse and pair census** (`second/reach.py`). DER-147 `Reach.carries` is only the sequence-to-map direction. The backtracking converse and the comparison with breadth-first search are absent. The second cost formula and the restricted orbit count are absent.
5. **Second-seed split enumeration** (`second/invariants.py`). `split_mono` is the monotonicity theorem. The backtracking values on the explored states are not restated. The rust labeling mirror does not read `evidence/second`.
6. **Third- and fourth-seed evidence censuses.** DER-149 and `additive_reach_containment.rs` decide containment and unique length on a grid of side 6. They do not reproduce the bra/free pair tables, the fourth two-term binomial, or the round-100 counts in `evidence/fourth`.
7. **Fifth seed, entire finite layer.** Orbit counts by (terms, total, destroyed givens), exploration agreement, the cost-raise classification, and the reach-graph check. No fifth carrier was found in `lean4/WitnessedDifference` or `code/rust`.
8. **Sixth seed, entire finite layer.** Diagonal orbit counts, the merged-loop loss formula, the "nothing refused" exploration, and the comparison with the fifth criterion. OWE-42 names the sixth loss only as an ingredient of the owed eighth statement.
9. **Seventh-seed orbit census and exploration**, including the two-term closed form. `part_fewest_changes` and `reach_criterion` are criteria on the ninth carrier, not this count.
10. **Eighth seed, entire finite layer.** Named two-relation cost (sixth cost of `r` plus the `s` total), reachability by the `r` part, and the joint orbit count with destroyed givens. OWE-42 records both the cost identity and the reach biconditional as open. `cost_adds_up` is the nothing-given substitute, not this seed.
11. **Ninth-seed counts past the rust bound, and the exploration certificate.** `two_relation_counts.rs` stops at `n ≤ 3`, total `≤ 6`, rounds `≤ 8`, and `p+q ≤ 3`. It does not check that the explorer and the orbit count agree. There is no DAG id for that rust file.
12. **Tenth tagged reading (C-L2).** Tagged depth versus size, and tagged reachability. `IdentificationUndo.lean` states one-change undo only. DER-172's census is every state with at most 4 terms and 3 assertions, and its header says the legacy reached-state counts are not reproduced. The relation-exchange observation in that rust file does not settle the legacy open item O2.

## Assumptions

- The same finite result means the same count, the same biconditional, or the same minimum on the same comparison class. A theorem on a restated carrier (lists or a grid, sum reading, no bra) is partial, not carried.
- `evidence/*.py` writers and the `leanreport` / `generate` wrappers are generators. Their outputs were confirmed present (`lean_axioms.txt` first lines for each in-scope seed, and the evidence directory layout). The numeric CSV bodies were not recomputed.
- Pure re-exports (`third/cost.py`, `third/orbits.py`, `third/follows.py`) are reference-only. The missing witness sits on the module that defines the procedure.
- `third/invariants.py` is partial rather than carried because the file is a scan of explored pairs, while `step_size` is a theorem about every step. The scan itself has no witness.
- No module is marked carried. Even where a closed form matches an opened theorem (`ninth/cost.py`, `seventh/cost.py`), the same file also evaluates a formula the docstring says does not survive, or sits on a different carrier.
- DER-503 is taken from the opened text of the OWE-41 node. The DER-503 node itself was not opened.
- `record_and_fill_cost.rs` and `triangle_blindness.rs` were opened and are not witnesses for these seeds (sixteenth record, twenty-fourth fills, and integer-table blindness).

## Files not opened

- Bodies of the exploration and evidence writers below the docstrings and the function names. The decision each file claims is taken from those docstrings and from the function names.
- Numeric rows of the evidence CSV and JSON files, other than the presence of the files and the first lines of each in-scope `lean_axioms.txt`.
- Legacy `lean4/{H3V7N5QF,Second,Third,Fourth,Fifth,Sixth,Seventh,Eighth,Ninth,Tenth}` proof bodies. They are the Python's cited source. The Omega reconstructions named above were opened instead.
- `code/eleventh` and later, `generate_eleventh.py` and later, `lean_report_eleventh.py` and later, and the `run_*.py` drivers.
- Full text of `carrying_map.rs` and `additive_reach_containment.rs` below the headers and the functions cited.
- Full text of `PairExcessCost.lean` and `TwoRelationChangeCost.lean` below the headers and the theorems cited (`reach_criterion`, `first_change_adds_term`, `fewest_changes_size`, `cost_adds_up`, `part_fewest_changes`).

## Unresolved questions

- Whether `part_fewest_changes` should later be accepted as the seventh seed's cost theorem, or only as a restriction of the ninth. This map leaves `seventh/cost.py` partial.
- The legacy upper bounds in `evidence/*/summary.json` were not read. The rust ninth bound is the one printed in `two_relation_counts.rs`. How far the legacy ninth count goes beyond `n ≤ 3` and total `≤ 6` is not restated here.
- `ninth/orbits.py` prints a round sequence in its docstring. This map does not decide whether that sequence matches the closed form on the next lines. The rust check compares the closed form with its own brute force inside its bound; it does not certify the docstring.
- No Omega node was found whose statement is the fifth or sixth cost-raise rule, the fifth exploration-versus-orbit identity, or the fourth two-term binomial through round 100. Absence is "no opened match", not a proof that none exists outside `lean4/WitnessedDifference` and `code/rust`.

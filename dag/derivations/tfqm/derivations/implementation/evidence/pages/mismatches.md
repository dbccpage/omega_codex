# Status and evidence mismatches

Part of the [evidence map](README.md). AuthorityEffect: None. Generated; every flag the grading rules raise is listed. A flag is a report, not a change: no node status was altered.

| Flag | Count |
|---|---|
| `proved_lean_below_e3`: PROVED_LEAN below E3: no cited Lean declaration is covered by a current replay receipt | 48 |
| `proved_lean_external_only`: PROVED_LEAN whose cited Lean lies only in external or sibling-atlas paths, none in this checkout | 48 |
| `receipt_not_current`: A replay receipt exists for a cited Lean file, but its sha256 no longer matches the file, it records a failure, or it records no passed axiom audit | 27 |
| `computational_no_runnable_test`: COMPUTATIONALLY_CHECKED with no in-repo runnable Rust or Python test cited | 147 |
| `proved_prose_no_in_repo_document`: PROVED_PROSE with no in-repo source document cited | 11 |
| `broken_reference`: A cited in-repo path or symbol cannot be found in this checkout | 1 |
| `receipt_names_uncited_module`: A replay receipt names this node for a Lean module that the node does not cite itself (a citation gap; the module is counted as evidence) | 11 |

## `proved_lean_below_e3` (48)

PROVED_LEAN below E3: no cited Lean declaration is covered by a current replay receipt. Ordered by downstream nodes, most first.

| Node | Stage | Status | Grade | Downstream | Detail |
|---|---|---|---|---|---|
| [PGW-SEALED-TERMINAL-STATEMENT](nodes/PGW-SEALED-TERMINAL-STATEMENT.md) | GENESIS | `PROVED_LEAN` | E0 | 175 | grade E0; 1 Lean reference(s) cited, 0 in this checkout |
| [PGW-GENESIS-THREE-AXIS-VERDICT](nodes/PGW-GENESIS-THREE-AXIS-VERDICT.md) | GENESIS | `PROVED_LEAN` | E0 | 168 | grade E0; 3 Lean reference(s) cited, 0 in this checkout |
| [PGW-RUNG2A-STAKE-DECLARED-LABEL](nodes/PGW-RUNG2A-STAKE-DECLARED-LABEL.md) | GENESIS | `PROVED_LEAN` | E0 | 165 | grade E0; 4 Lean reference(s) cited, 0 in this checkout |
| [PGW-RUNG3-FIRST-DEMAND-INDEX](nodes/PGW-RUNG3-FIRST-DEMAND-INDEX.md) | GENESIS | `PROVED_LEAN` | E0 | 163 | grade E0; 5 Lean reference(s) cited, 0 in this checkout |
| [PGW-RUNG4-INDEX-UP-TO-ISOMORPHISM](nodes/PGW-RUNG4-INDEX-UP-TO-ISOMORPHISM.md) | GENESIS | `PROVED_LEAN` | E0 | 162 | grade E0; 3 Lean reference(s) cited, 0 in this checkout |
| [PGW-RUNG5-SYMMETRY-ALONG-HISTORY](nodes/PGW-RUNG5-SYMMETRY-ALONG-HISTORY.md) | GENESIS | `PROVED_LEAN` | E0 | 161 | grade E0; 3 Lean reference(s) cited, 0 in this checkout |
| [PGW-RUNG6-SUCCESSION-ELEMENT-COUNT](nodes/PGW-RUNG6-SUCCESSION-ELEMENT-COUNT.md) | GENESIS | `PROVED_LEAN` | E0 | 160 | grade E0; 3 Lean reference(s) cited, 0 in this checkout |
| [PGW-RUNG7-DURATION-UNDER-CHANGING](nodes/PGW-RUNG7-DURATION-UNDER-CHANGING.md) | GENESIS | `PROVED_LEAN` | E0 | 159 | grade E0; 2 Lean reference(s) cited, 0 in this checkout |
| [PGW-RUNG8-ELEMENT-COUNT-ACROSS-ISO](nodes/PGW-RUNG8-ELEMENT-COUNT-ACROSS-ISO.md) | GENESIS | `PROVED_LEAN` | E0 | 158 | grade E0; 3 Lean reference(s) cited, 0 in this checkout |
| [PGW-RUNG9-TWO-NESS-OBSERVATIONAL-CLASSES](nodes/PGW-RUNG9-TWO-NESS-OBSERVATIONAL-CLASSES.md) | GENESIS | `PROVED_LEAN` | E0 | 157 | grade E0; 3 Lean reference(s) cited, 0 in this checkout |
| [PGW-RUNG10-RESPONDER-ADJACENCY-REACH](nodes/PGW-RUNG10-RESPONDER-ADJACENCY-REACH.md) | GENESIS | `PROVED_LEAN` | E0 | 156 | grade E0; 3 Lean reference(s) cited, 0 in this checkout |
| [PGW-C1-ENGINE-CLASS-144](nodes/PGW-C1-ENGINE-CLASS-144.md) | GENESIS | `PROVED_LEAN` | E0 | 155 | grade E0; 4 Lean reference(s) cited, 0 in this checkout |
| [PGW-RUNG2B-STAKE-MENU](nodes/PGW-RUNG2B-STAKE-MENU.md) | GENESIS | `PROVED_LEAN` | E0 | 73 | grade E0; 3 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-FAILED-SAMENESS](nodes/PGW-WDP-FAILED-SAMENESS.md) | WDP | `PROVED_LEAN` | E0 | 39 | grade E0; 4 Lean reference(s) cited, 0 in this checkout |
| [PGW-SN-POSTNIKOV-REFUSAL](nodes/PGW-SN-POSTNIKOV-REFUSAL.md) | MSSN_SN | `PROVED_LEAN` | E0 | 36 | grade E0; 2 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-TRICHOTOMY-BOUNDS](nodes/PGW-WDP-TRICHOTOMY-BOUNDS.md) | WDP | `PROVED_LEAN` | E0 | 31 | grade E0; 5 Lean reference(s) cited, 0 in this checkout |
| [PGW-WD2-WORD-KERNEL-AGREEMENT](nodes/PGW-WD2-WORD-KERNEL-AGREEMENT.md) | WDP | `PROVED_LEAN` | E0 | 28 | grade E0; 2 Lean reference(s) cited, 0 in this checkout |
| [PGW-WD2-REFINEMENT-STABILIZATION](nodes/PGW-WD2-REFINEMENT-STABILIZATION.md) | WDP | `PROVED_LEAN` | E0 | 27 | grade E0; 5 Lean reference(s) cited, 0 in this checkout |
| [PGW-WD2-SHARP-STABILIZATION-BOUND](nodes/PGW-WD2-SHARP-STABILIZATION-BOUND.md) | WDP | `PROVED_LEAN` | E0 | 26 | grade E0; 3 Lean reference(s) cited, 0 in this checkout |
| [PGW-WD2-NO-ESCAPE-UPDATE-CONGRUENCE](nodes/PGW-WD2-NO-ESCAPE-UPDATE-CONGRUENCE.md) | WDP | `PROVED_LEAN` | E0 | 25 | grade E0; 2 Lean reference(s) cited, 0 in this checkout |
| [PGW-WD2-SHORTEST-SEPARATING-WORD](nodes/PGW-WD2-SHORTEST-SEPARATING-WORD.md) | WDP | `PROVED_LEAN` | E0 | 24 | grade E0; 1 Lean reference(s) cited, 0 in this checkout |
| [PGW-WD2-FACTORED-REPORT-PRESERVATION](nodes/PGW-WD2-FACTORED-REPORT-PRESERVATION.md) | WDP | `PROVED_LEAN` | E0 | 23 | grade E0; 3 Lean reference(s) cited, 0 in this checkout |
| [PGW-WD2-MINIMAL-DETERMINISTIC-QUOTIENT](nodes/PGW-WD2-MINIMAL-DETERMINISTIC-QUOTIENT.md) | WDP | `PROVED_LEAN` | E0 | 22 | grade E0; 2 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-BRIDGE-O01-CARRIER-CUT-GENESIS](nodes/PGW-WDP-BRIDGE-O01-CARRIER-CUT-GENESIS.md) | WDP | `PROVED_LEAN` | E0 | 21 | grade E0; 4 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-BRIDGE-O02-OBSERVER-REPAIR](nodes/PGW-WDP-BRIDGE-O02-OBSERVER-REPAIR.md) | WDP | `PROVED_LEAN` | E0 | 20 | grade E0; 6 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-BRIDGE-O03-GUARDED-HISTORY-COHERENCE](nodes/PGW-WDP-BRIDGE-O03-GUARDED-HISTORY-COHERENCE.md) | WDP | `PROVED_LEAN` | E0 | 19 | grade E0; 4 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-BRIDGE-O04-TENSOR-RECONSTRUCTION](nodes/PGW-WDP-BRIDGE-O04-TENSOR-RECONSTRUCTION.md) | WDP | `PROVED_LEAN` | E0 | 18 | grade E0; 4 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-BRIDGE-O05-AUTHORIZATION-FIREWALL](nodes/PGW-WDP-BRIDGE-O05-AUTHORIZATION-FIREWALL.md) | WDP | `PROVED_LEAN` | E0 | 17 | grade E0; 5 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-OUT-1-SHARP-OBSERVER-COMPLETION](nodes/PGW-WDP-OUT-1-SHARP-OBSERVER-COMPLETION.md) | WDP | `PROVED_LEAN` | E0 | 16 | grade E0; 3 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-OUT-2-GUARDED-SWAP-COHERENCE](nodes/PGW-WDP-OUT-2-GUARDED-SWAP-COHERENCE.md) | WDP | `PROVED_LEAN` | E0 | 15 | grade E0; 5 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-OUT-3-REALIZABLE-FUTURE-OBSERVATION](nodes/PGW-WDP-OUT-3-REALIZABLE-FUTURE-OBSERVATION.md) | WDP | `PROVED_LEAN` | E0 | 14 | grade E0; 2 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-OUT-4-REJECTION-RULE-REUSE](nodes/PGW-WDP-OUT-4-REJECTION-RULE-REUSE.md) | WDP | `PROVED_LEAN` | E0 | 13 | grade E0; 5 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-OUT-5-FUTURE-FAITHFUL-COMPRESSION](nodes/PGW-WDP-OUT-5-FUTURE-FAITHFUL-COMPRESSION.md) | WDP | `PROVED_LEAN` | E0 | 12 | grade E0; 5 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-ADDITIVE-TENSOR-COMPLETION](nodes/PGW-WDP-ADDITIVE-TENSOR-COMPLETION.md) | WDP | `PROVED_LEAN` | E0 | 11 | grade E0; 2 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-DAGGER-OBSERVER-GRAM-RADICAL](nodes/PGW-WDP-DAGGER-OBSERVER-GRAM-RADICAL.md) | WDP | `PROVED_LEAN` | E0 | 10 | grade E0; 2 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-FINITE-HERMITIANIZATION](nodes/PGW-WDP-FINITE-HERMITIANIZATION.md) | WDP | `PROVED_LEAN` | E0 | 9 | grade E0; 2 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-BORN-RULE-NONSELECTION](nodes/PGW-WDP-BORN-RULE-NONSELECTION.md) | WDP | `PROVED_LEAN` | E0 | 8 | grade E0; 5 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-DEGREE-K-TORSION-BALANCE](nodes/PGW-WDP-DEGREE-K-TORSION-BALANCE.md) | WDP | `PROVED_LEAN` | E0 | 8 | grade E0; 4 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-EXACT-SCALAR-HADAMARD-OBSTRUCTION](nodes/PGW-WDP-EXACT-SCALAR-HADAMARD-OBSTRUCTION.md) | WDP | `PROVED_LEAN` | E0 | 7 | grade E0; 5 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-AFFINE-THICKENING-CONJECTURE](nodes/PGW-WDP-AFFINE-THICKENING-CONJECTURE.md) | WDP | `PROVED_LEAN` | E0 | 6 | grade E0; 5 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-MERON-M1-CORRELATION-ESTIMATES](nodes/PGW-WDP-MERON-M1-CORRELATION-ESTIMATES.md) | WDP | `PROVED_LEAN` | E0 | 5 | grade E0; 4 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-MERON-M2-CUMULANT-BOUNDS](nodes/PGW-WDP-MERON-M2-CUMULANT-BOUNDS.md) | WDP | `PROVED_LEAN` | E0 | 4 | grade E0; 3 Lean reference(s) cited, 0 in this checkout |
| [FQ-IMPL-WDP-AMPLITUDE-BRIDGE](nodes/FQ-IMPL-WDP-AMPLITUDE-BRIDGE.md) | IMPLEMENTATION | `PROVED_LEAN` | E0 | 3 | grade E0; 6 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-MERON-M3-SPECTRAL-GAP-BYPASS](nodes/PGW-WDP-MERON-M3-SPECTRAL-GAP-BYPASS.md) | WDP | `PROVED_LEAN` | E0 | 3 | grade E0; 3 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-MERON-M4-NATIVE-ADAPTERS](nodes/PGW-WDP-MERON-M4-NATIVE-ADAPTERS.md) | WDP | `PROVED_LEAN` | E0 | 2 | grade E0; 4 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-MERON-M5-TORIC-NOISE-REPAIR](nodes/PGW-WDP-MERON-M5-TORIC-NOISE-REPAIR.md) | WDP | `PROVED_LEAN` | E0 | 1 | grade E0; 5 Lean reference(s) cited, 0 in this checkout |
| [PG-GEN-SAMENESS-REFINEMENTS](nodes/PG-GEN-SAMENESS-REFINEMENTS.md) | GENESIS | `PROVED_LEAN` | E0 | 0 | grade E0; 7 Lean reference(s) cited, 0 in this checkout |
| [PGW-WDP-MERON-SPACETIME-LIMIT](nodes/PGW-WDP-MERON-SPACETIME-LIMIT.md) | WDP | `PROVED_LEAN` | E0 | 0 | grade E0; 4 Lean reference(s) cited, 0 in this checkout |

## `proved_lean_external_only` (48)

PROVED_LEAN whose cited Lean lies only in external or sibling-atlas paths, none in this checkout. Ordered by downstream nodes, most first.

| Node | Stage | Status | Grade | Downstream | Detail |
|---|---|---|---|---|---|
| [PGW-SEALED-TERMINAL-STATEMENT](nodes/PGW-SEALED-TERMINAL-STATEMENT.md) | GENESIS | `PROVED_LEAN` | E0 | 175 | all 1 cited Lean reference(s) lie outside this checkout |
| [PGW-GENESIS-THREE-AXIS-VERDICT](nodes/PGW-GENESIS-THREE-AXIS-VERDICT.md) | GENESIS | `PROVED_LEAN` | E0 | 168 | all 3 cited Lean reference(s) lie outside this checkout |
| [PGW-RUNG2A-STAKE-DECLARED-LABEL](nodes/PGW-RUNG2A-STAKE-DECLARED-LABEL.md) | GENESIS | `PROVED_LEAN` | E0 | 165 | all 4 cited Lean reference(s) lie outside this checkout |
| [PGW-RUNG3-FIRST-DEMAND-INDEX](nodes/PGW-RUNG3-FIRST-DEMAND-INDEX.md) | GENESIS | `PROVED_LEAN` | E0 | 163 | all 5 cited Lean reference(s) lie outside this checkout |
| [PGW-RUNG4-INDEX-UP-TO-ISOMORPHISM](nodes/PGW-RUNG4-INDEX-UP-TO-ISOMORPHISM.md) | GENESIS | `PROVED_LEAN` | E0 | 162 | all 3 cited Lean reference(s) lie outside this checkout |
| [PGW-RUNG5-SYMMETRY-ALONG-HISTORY](nodes/PGW-RUNG5-SYMMETRY-ALONG-HISTORY.md) | GENESIS | `PROVED_LEAN` | E0 | 161 | all 3 cited Lean reference(s) lie outside this checkout |
| [PGW-RUNG6-SUCCESSION-ELEMENT-COUNT](nodes/PGW-RUNG6-SUCCESSION-ELEMENT-COUNT.md) | GENESIS | `PROVED_LEAN` | E0 | 160 | all 3 cited Lean reference(s) lie outside this checkout |
| [PGW-RUNG7-DURATION-UNDER-CHANGING](nodes/PGW-RUNG7-DURATION-UNDER-CHANGING.md) | GENESIS | `PROVED_LEAN` | E0 | 159 | all 2 cited Lean reference(s) lie outside this checkout |
| [PGW-RUNG8-ELEMENT-COUNT-ACROSS-ISO](nodes/PGW-RUNG8-ELEMENT-COUNT-ACROSS-ISO.md) | GENESIS | `PROVED_LEAN` | E0 | 158 | all 3 cited Lean reference(s) lie outside this checkout |
| [PGW-RUNG9-TWO-NESS-OBSERVATIONAL-CLASSES](nodes/PGW-RUNG9-TWO-NESS-OBSERVATIONAL-CLASSES.md) | GENESIS | `PROVED_LEAN` | E0 | 157 | all 3 cited Lean reference(s) lie outside this checkout |
| [PGW-RUNG10-RESPONDER-ADJACENCY-REACH](nodes/PGW-RUNG10-RESPONDER-ADJACENCY-REACH.md) | GENESIS | `PROVED_LEAN` | E0 | 156 | all 3 cited Lean reference(s) lie outside this checkout |
| [PGW-C1-ENGINE-CLASS-144](nodes/PGW-C1-ENGINE-CLASS-144.md) | GENESIS | `PROVED_LEAN` | E0 | 155 | all 4 cited Lean reference(s) lie outside this checkout |
| [PGW-RUNG2B-STAKE-MENU](nodes/PGW-RUNG2B-STAKE-MENU.md) | GENESIS | `PROVED_LEAN` | E0 | 73 | all 3 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-FAILED-SAMENESS](nodes/PGW-WDP-FAILED-SAMENESS.md) | WDP | `PROVED_LEAN` | E0 | 39 | all 4 cited Lean reference(s) lie outside this checkout |
| [PGW-SN-POSTNIKOV-REFUSAL](nodes/PGW-SN-POSTNIKOV-REFUSAL.md) | MSSN_SN | `PROVED_LEAN` | E0 | 36 | all 2 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-TRICHOTOMY-BOUNDS](nodes/PGW-WDP-TRICHOTOMY-BOUNDS.md) | WDP | `PROVED_LEAN` | E0 | 31 | all 5 cited Lean reference(s) lie outside this checkout |
| [PGW-WD2-WORD-KERNEL-AGREEMENT](nodes/PGW-WD2-WORD-KERNEL-AGREEMENT.md) | WDP | `PROVED_LEAN` | E0 | 28 | all 2 cited Lean reference(s) lie outside this checkout |
| [PGW-WD2-REFINEMENT-STABILIZATION](nodes/PGW-WD2-REFINEMENT-STABILIZATION.md) | WDP | `PROVED_LEAN` | E0 | 27 | all 5 cited Lean reference(s) lie outside this checkout |
| [PGW-WD2-SHARP-STABILIZATION-BOUND](nodes/PGW-WD2-SHARP-STABILIZATION-BOUND.md) | WDP | `PROVED_LEAN` | E0 | 26 | all 3 cited Lean reference(s) lie outside this checkout |
| [PGW-WD2-NO-ESCAPE-UPDATE-CONGRUENCE](nodes/PGW-WD2-NO-ESCAPE-UPDATE-CONGRUENCE.md) | WDP | `PROVED_LEAN` | E0 | 25 | all 2 cited Lean reference(s) lie outside this checkout |
| [PGW-WD2-SHORTEST-SEPARATING-WORD](nodes/PGW-WD2-SHORTEST-SEPARATING-WORD.md) | WDP | `PROVED_LEAN` | E0 | 24 | all 1 cited Lean reference(s) lie outside this checkout |
| [PGW-WD2-FACTORED-REPORT-PRESERVATION](nodes/PGW-WD2-FACTORED-REPORT-PRESERVATION.md) | WDP | `PROVED_LEAN` | E0 | 23 | all 3 cited Lean reference(s) lie outside this checkout |
| [PGW-WD2-MINIMAL-DETERMINISTIC-QUOTIENT](nodes/PGW-WD2-MINIMAL-DETERMINISTIC-QUOTIENT.md) | WDP | `PROVED_LEAN` | E0 | 22 | all 2 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-BRIDGE-O01-CARRIER-CUT-GENESIS](nodes/PGW-WDP-BRIDGE-O01-CARRIER-CUT-GENESIS.md) | WDP | `PROVED_LEAN` | E0 | 21 | all 4 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-BRIDGE-O02-OBSERVER-REPAIR](nodes/PGW-WDP-BRIDGE-O02-OBSERVER-REPAIR.md) | WDP | `PROVED_LEAN` | E0 | 20 | all 6 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-BRIDGE-O03-GUARDED-HISTORY-COHERENCE](nodes/PGW-WDP-BRIDGE-O03-GUARDED-HISTORY-COHERENCE.md) | WDP | `PROVED_LEAN` | E0 | 19 | all 4 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-BRIDGE-O04-TENSOR-RECONSTRUCTION](nodes/PGW-WDP-BRIDGE-O04-TENSOR-RECONSTRUCTION.md) | WDP | `PROVED_LEAN` | E0 | 18 | all 4 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-BRIDGE-O05-AUTHORIZATION-FIREWALL](nodes/PGW-WDP-BRIDGE-O05-AUTHORIZATION-FIREWALL.md) | WDP | `PROVED_LEAN` | E0 | 17 | all 5 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-OUT-1-SHARP-OBSERVER-COMPLETION](nodes/PGW-WDP-OUT-1-SHARP-OBSERVER-COMPLETION.md) | WDP | `PROVED_LEAN` | E0 | 16 | all 3 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-OUT-2-GUARDED-SWAP-COHERENCE](nodes/PGW-WDP-OUT-2-GUARDED-SWAP-COHERENCE.md) | WDP | `PROVED_LEAN` | E0 | 15 | all 5 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-OUT-3-REALIZABLE-FUTURE-OBSERVATION](nodes/PGW-WDP-OUT-3-REALIZABLE-FUTURE-OBSERVATION.md) | WDP | `PROVED_LEAN` | E0 | 14 | all 2 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-OUT-4-REJECTION-RULE-REUSE](nodes/PGW-WDP-OUT-4-REJECTION-RULE-REUSE.md) | WDP | `PROVED_LEAN` | E0 | 13 | all 5 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-OUT-5-FUTURE-FAITHFUL-COMPRESSION](nodes/PGW-WDP-OUT-5-FUTURE-FAITHFUL-COMPRESSION.md) | WDP | `PROVED_LEAN` | E0 | 12 | all 5 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-ADDITIVE-TENSOR-COMPLETION](nodes/PGW-WDP-ADDITIVE-TENSOR-COMPLETION.md) | WDP | `PROVED_LEAN` | E0 | 11 | all 2 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-DAGGER-OBSERVER-GRAM-RADICAL](nodes/PGW-WDP-DAGGER-OBSERVER-GRAM-RADICAL.md) | WDP | `PROVED_LEAN` | E0 | 10 | all 2 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-FINITE-HERMITIANIZATION](nodes/PGW-WDP-FINITE-HERMITIANIZATION.md) | WDP | `PROVED_LEAN` | E0 | 9 | all 2 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-BORN-RULE-NONSELECTION](nodes/PGW-WDP-BORN-RULE-NONSELECTION.md) | WDP | `PROVED_LEAN` | E0 | 8 | all 5 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-DEGREE-K-TORSION-BALANCE](nodes/PGW-WDP-DEGREE-K-TORSION-BALANCE.md) | WDP | `PROVED_LEAN` | E0 | 8 | all 4 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-EXACT-SCALAR-HADAMARD-OBSTRUCTION](nodes/PGW-WDP-EXACT-SCALAR-HADAMARD-OBSTRUCTION.md) | WDP | `PROVED_LEAN` | E0 | 7 | all 5 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-AFFINE-THICKENING-CONJECTURE](nodes/PGW-WDP-AFFINE-THICKENING-CONJECTURE.md) | WDP | `PROVED_LEAN` | E0 | 6 | all 5 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-MERON-M1-CORRELATION-ESTIMATES](nodes/PGW-WDP-MERON-M1-CORRELATION-ESTIMATES.md) | WDP | `PROVED_LEAN` | E0 | 5 | all 4 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-MERON-M2-CUMULANT-BOUNDS](nodes/PGW-WDP-MERON-M2-CUMULANT-BOUNDS.md) | WDP | `PROVED_LEAN` | E0 | 4 | all 3 cited Lean reference(s) lie outside this checkout |
| [FQ-IMPL-WDP-AMPLITUDE-BRIDGE](nodes/FQ-IMPL-WDP-AMPLITUDE-BRIDGE.md) | IMPLEMENTATION | `PROVED_LEAN` | E0 | 3 | all 6 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-MERON-M3-SPECTRAL-GAP-BYPASS](nodes/PGW-WDP-MERON-M3-SPECTRAL-GAP-BYPASS.md) | WDP | `PROVED_LEAN` | E0 | 3 | all 3 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-MERON-M4-NATIVE-ADAPTERS](nodes/PGW-WDP-MERON-M4-NATIVE-ADAPTERS.md) | WDP | `PROVED_LEAN` | E0 | 2 | all 4 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-MERON-M5-TORIC-NOISE-REPAIR](nodes/PGW-WDP-MERON-M5-TORIC-NOISE-REPAIR.md) | WDP | `PROVED_LEAN` | E0 | 1 | all 5 cited Lean reference(s) lie outside this checkout |
| [PG-GEN-SAMENESS-REFINEMENTS](nodes/PG-GEN-SAMENESS-REFINEMENTS.md) | GENESIS | `PROVED_LEAN` | E0 | 0 | all 7 cited Lean reference(s) lie outside this checkout |
| [PGW-WDP-MERON-SPACETIME-LIMIT](nodes/PGW-WDP-MERON-SPACETIME-LIMIT.md) | WDP | `PROVED_LEAN` | E0 | 0 | all 4 cited Lean reference(s) lie outside this checkout |

## `receipt_not_current` (27)

A replay receipt exists for a cited Lean file, but its sha256 no longer matches the file, it records a failure, or it records no passed axiom audit. Ordered by downstream nodes, most first.

| Node | Stage | Status | Grade | Downstream | Detail |
|---|---|---|---|---|---|
| [DS-QM071-ENTANGLEMENT-WITNESS-SOUNDNESS](nodes/DS-QM071-ENTANGLEMENT-WITNESS-SOUNDNESS.md) | FINITE_QM_STRUCTURE | `PROVED_LEAN` | E3 | 87 | fm/lean/Math/QuantumInfo/DualWitness.lean: replay failed against 1 receipt(s) |
| [CT-MARLETTO-VEDRAL-2017-SOURCE](nodes/CT-MARLETTO-VEDRAL-2017-SOURCE.md) | CONSTRUCTOR_THEORY | `SOURCE_RECORD` | E1 | 66 | fm/lean/Math/QuantumInfo/DualWitness.lean: replay failed against 1 receipt(s) |
| [FQ-CONTEXTUALITY-CECH-F2](nodes/FQ-CONTEXTUALITY-CECH-F2.md) | FINITE_QM_CORE | `PROVED_LEAN` | E3 | 51 | fm/lean/Math/QuantumInfo/DualWitness.lean: replay failed against 1 receipt(s) |
| [DS-QM120-MERMIN-PERES-F2-OBSTRUCTION](nodes/DS-QM120-MERMIN-PERES-F2-OBSTRUCTION.md) | FINITE_QM_STRUCTURE | `PROVED_LEAN` | E3 | 50 | fm/lean/Math/QuantumInfo/DualWitness.lean: replay failed against 1 receipt(s) |
| [TFQ-0213](nodes/TFQ-0213.md) | ENGINE_CUSTODY | `SOURCE_RECORD` | E1 | 20 | fm/lean/Math/QuantumInfo/DualWitness.lean: replay failed against 1 receipt(s) |
| [TFQ-0225](nodes/TFQ-0225.md) | ENGINE_CUSTODY | `SOURCE_RECORD` | E1 | 8 | fm/lean/Math/QuantumInfo/DualWitness.lean: replay failed against 1 receipt(s) |
| [FQ-GAP-STONE-CONTINUOUS-TIME](nodes/FQ-GAP-STONE-CONTINUOUS-TIME.md) | FINITE_QM_DYNAMICS | `CONDITIONAL` | E3 | 2 | lean4/U1PhaseSynthesis.lean: replay failed against 1 receipt(s) |
| [FQ-GAP-STONE-CONTINUOUS-TIME](nodes/FQ-GAP-STONE-CONTINUOUS-TIME.md) | FINITE_QM_DYNAMICS | `CONDITIONAL` | E3 | 2 | lean4/U1QuadraticTowerAndCayleyStone.lean: replay failed against 1 receipt(s) |
| [FQ-GAP-STONE-CONTINUOUS-TIME](nodes/FQ-GAP-STONE-CONTINUOUS-TIME.md) | FINITE_QM_DYNAMICS | `CONDITIONAL` | E3 | 2 | lean4/U1QuadraticTowerAndCayleyStone.lean: replay failed against 1 receipt(s) |
| [FQ-GAP-STONE-CONTINUOUS-TIME](nodes/FQ-GAP-STONE-CONTINUOUS-TIME.md) | FINITE_QM_DYNAMICS | `CONDITIONAL` | E3 | 2 | lean4/U1QuadraticTowerAndCayleyStone.lean: replay failed against 1 receipt(s) |
| [FQ-GAP-STONE-CONTINUOUS-TIME](nodes/FQ-GAP-STONE-CONTINUOUS-TIME.md) | FINITE_QM_DYNAMICS | `CONDITIONAL` | E3 | 2 | lean4/U1QuadraticTowerAndCayleyStone.lean: replay failed against 1 receipt(s) |
| [FQ-GAP-STONE-CONTINUOUS-TIME](nodes/FQ-GAP-STONE-CONTINUOUS-TIME.md) | FINITE_QM_DYNAMICS | `CONDITIONAL` | E3 | 2 | lean4/U1QuadraticTowerAndCayleyStone.lean: replay failed against 1 receipt(s) |
| [FQ-GAP-U1-CIRCLE](nodes/FQ-GAP-U1-CIRCLE.md) | FINITE_QM_CORE | `CONDITIONAL` | E3 | 2 | lean4/U1CayleyProjectiveCircle.lean: replay failed against 1 receipt(s) |
| [FQ-GAP-U1-CIRCLE](nodes/FQ-GAP-U1-CIRCLE.md) | FINITE_QM_CORE | `CONDITIONAL` | E3 | 2 | lean4/U1CayleyProjectiveCircle.lean: replay failed against 1 receipt(s) |
| [FQ-GAP-U1-CIRCLE](nodes/FQ-GAP-U1-CIRCLE.md) | FINITE_QM_CORE | `CONDITIONAL` | E3 | 2 | lean4/U1PhaseSynthesis.lean: replay failed against 1 receipt(s) |
| [FQ-GAP-U1-CIRCLE](nodes/FQ-GAP-U1-CIRCLE.md) | FINITE_QM_CORE | `CONDITIONAL` | E3 | 2 | lean4/U1PhaseSynthesis.lean: replay failed against 1 receipt(s) |
| [FQ-GAP-U1-CIRCLE](nodes/FQ-GAP-U1-CIRCLE.md) | FINITE_QM_CORE | `CONDITIONAL` | E3 | 2 | lean4/U1PythagoreanObstruction.lean: replay failed against 1 receipt(s) |
| [FQ-GAP-U1-CIRCLE](nodes/FQ-GAP-U1-CIRCLE.md) | FINITE_QM_CORE | `CONDITIONAL` | E3 | 2 | lean4/U1QuadraticTowerAndCayleyStone.lean: replay failed against 1 receipt(s) |
| [FQ-GAP-U1-CIRCLE](nodes/FQ-GAP-U1-CIRCLE.md) | FINITE_QM_CORE | `CONDITIONAL` | E3 | 2 | lean4/U1QuadraticTowerAndCayleyStone.lean: replay failed against 1 receipt(s) |
| [FQ-TRACE-ZERO-DUALITY-K23](nodes/FQ-TRACE-ZERO-DUALITY-K23.md) | FINITE_QM_CORE | `COMPUTATIONALLY_CHECKED` | E3 | 2 | fm/lean/Math/QuantumInfo/DualWitness.lean: replay failed against 1 receipt(s) |
| [GP-GAP-EXACT-DUALITY](nodes/GP-GAP-EXACT-DUALITY.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 1 | fm/lean/Math/QuantumInfo/DualWitness.lean: replay failed against 1 receipt(s) |
| [CT-ENTANGLING-PHASE-FINITE-TARGET](nodes/CT-ENTANGLING-PHASE-FINITE-TARGET.md) | CONSTRUCTOR_THEORY | `PROVED_LEAN` | E3 | 0 | fm/lean/Math/QuantumInfo/DualWitness.lean: replay failed against 1 receipt(s) |
| [DS-QM080-IMPORT-FREE-TRACE-NORM-CORE](nodes/DS-QM080-IMPORT-FREE-TRACE-NORM-CORE.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 0 | fm/lean/Math/QuantumInfo/DualWitness.lean: replay failed against 1 receipt(s) |
| [TFQ-0316](nodes/TFQ-0316.md) | FINITE_HILBERT | `SOURCE_RECORD` | E2 | 0 | fm/lean/Math/QuantumInfo/DualWitness.lean: replay failed against 1 receipt(s) |
| [TFQ-0316](nodes/TFQ-0316.md) | FINITE_HILBERT | `SOURCE_RECORD` | E2 | 0 | fm/lean/Math/QuantumInfo/DualWitness.lean: replay failed against 1 receipt(s) |
| [TFQ-0316](nodes/TFQ-0316.md) | FINITE_HILBERT | `SOURCE_RECORD` | E2 | 0 | fm/lean/Math/QuantumInfo/DualWitness.lean: replay failed against 1 receipt(s) |
| [TFQ-0316](nodes/TFQ-0316.md) | FINITE_HILBERT | `SOURCE_RECORD` | E2 | 0 | fm/lean/Math/QuantumInfo/DualWitness.lean: replay failed against 1 receipt(s) |

## `computational_no_runnable_test` (147)

COMPUTATIONALLY_CHECKED with no in-repo runnable Rust or Python test cited. Ordered by downstream nodes, most first.

| Node | Stage | Status | Grade | Downstream | Detail |
|---|---|---|---|---|---|
| [DS-QM070-PRODUCT-NONFACTORIZATION](nodes/DS-QM070-PRODUCT-NONFACTORIZATION.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 89 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM062-U1-SELECTOR-LAYERS](nodes/DS-QM062-U1-SELECTOR-LAYERS.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 72 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM063-HOLONOMY-COHERENT-INTENSITY](nodes/DS-QM063-HOLONOMY-COHERENT-INTENSITY.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 57 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [COMP-C1-FIRST-SEPARATION-REPLAY](nodes/COMP-C1-FIRST-SEPARATION-REPLAY.md) | COMPUTATION | `COMPUTATIONALLY_CHECKED` | E3 | 43 | 3 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0125](nodes/TFQ-0125.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 40 | 3 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0126](nodes/TFQ-0126.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 39 | 3 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0127](nodes/TFQ-0127.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 38 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0129](nodes/TFQ-0129.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 34 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0013](nodes/TFQ-0013.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E1 | 33 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0166](nodes/TFQ-0166.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 33 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0015](nodes/TFQ-0015.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E1 | 31 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0131](nodes/TFQ-0131.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 30 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0018](nodes/TFQ-0018.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E1 | 28 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0019](nodes/TFQ-0019.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E1 | 27 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0020](nodes/TFQ-0020.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E1 | 26 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0021](nodes/TFQ-0021.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E1 | 25 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0022](nodes/TFQ-0022.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E1 | 24 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0023](nodes/TFQ-0023.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E1 | 23 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0043](nodes/TFQ-0043.md) | FINITE_TOPOLOGICAL | `COMPUTATIONALLY_CHECKED` | E1 | 23 | 2 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0024](nodes/TFQ-0024.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E1 | 20 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0133](nodes/TFQ-0133.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 20 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM073-FINITE-CHSH-AND-PR-BOX](nodes/DS-QM073-FINITE-CHSH-AND-PR-BOX.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 19 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0025](nodes/TFQ-0025.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E1 | 19 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0197](nodes/TFQ-0197.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 17 | 3 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM102-SYNDROME-CAPACITY-BOUND](nodes/DS-QM102-SYNDROME-CAPACITY-BOUND.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 16 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM074-NO-SIGNALING-MARGINAL](nodes/DS-QM074-NO-SIGNALING-MARGINAL.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 15 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM110-111-LQG-GR-KINEMATICAL-SHADOWS](nodes/DS-QM110-111-LQG-GR-KINEMATICAL-SHADOWS.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 15 | 3 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0028](nodes/TFQ-0028.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E1 | 15 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0048](nodes/TFQ-0048.md) | FINITE_TOPOLOGICAL | `COMPUTATIONALLY_CHECKED` | E0 | 15 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0198](nodes/TFQ-0198.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 15 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0029](nodes/TFQ-0029.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E1 | 14 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0030](nodes/TFQ-0030.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E1 | 13 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM061-BUILDABILITY-SET-S](nodes/DS-QM061-BUILDABILITY-SET-S.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 12 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM030-UNGRADED-OVERCOUNT](nodes/DS-QM030-UNGRADED-OVERCOUNT.md) | FINITE_QM_DYNAMICS | `COMPUTATIONALLY_CHECKED` | E3 | 9 | 2 in-repo Rust or Python symbol(s) cited, none a test |
| [FQ-CABELLO-FRAME-POLYTOPE-146](nodes/FQ-CABELLO-FRAME-POLYTOPE-146.md) | FINITE_QM_CORE | `COMPUTATIONALLY_CHECKED` | E3 | 9 | 2 in-repo Rust or Python symbol(s) cited, none a test |
| [FQ-POWER-RULE-P2-SELECTION](nodes/FQ-POWER-RULE-P2-SELECTION.md) | FINITE_QM_CORE | `COMPUTATIONALLY_CHECKED` | E3 | 9 | 2 in-repo Rust or Python symbol(s) cited, none a test |
| [FQ-SORKIN-READOUT-CLASS-QM208](nodes/FQ-SORKIN-READOUT-CLASS-QM208.md) | FINITE_QM_CORE | `COMPUTATIONALLY_CHECKED` | E3 | 9 | 2 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0144](nodes/TFQ-0144.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 9 | 2 in-repo Rust or Python symbol(s) cited, none a test |
| [AUTH-TC0-TAPE-CONTROL-TYPING](nodes/AUTH-TC0-TAPE-CONTROL-TYPING.md) | COMPUTATION | `COMPUTATIONALLY_CHECKED` | E3 | 8 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [AUTH-TC2-FINITE-TRANSITION-CONTRACT](nodes/AUTH-TC2-FINITE-TRANSITION-CONTRACT.md) | COMPUTATION | `COMPUTATIONALLY_CHECKED` | E3 | 7 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0146](nodes/TFQ-0146.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 7 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [L1-QM122-CIRCLE-SELECTOR-BOUNDARY](nodes/L1-QM122-CIRCLE-SELECTOR-BOUNDARY.md) | L1_TO_L2 | `COMPUTATIONALLY_CHECKED` | E3 | 6 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0137](nodes/TFQ-0137.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 6 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM082-STOCHASTIC-KERNEL-CPTP-DIAGONAL](nodes/DS-QM082-STOCHASTIC-KERNEL-CPTP-DIAGONAL.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 5 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0147](nodes/TFQ-0147.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 5 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0154](nodes/TFQ-0154.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 5 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM090-092-AUTHORITY-FIREWALL](nodes/DS-QM090-092-AUTHORITY-FIREWALL.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 4 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [FQ-DISCRETE-DYNAMICS-DICHOTOMY](nodes/FQ-DISCRETE-DYNAMICS-DICHOTOMY.md) | FINITE_QM_DYNAMICS | `COMPUTATIONALLY_CHECKED` | E3 | 4 | 2 in-repo Rust or Python symbol(s) cited, none a test |
| [PGW-ALPHA-LICENSE-BINDING-M1-M8](nodes/PGW-ALPHA-LICENSE-BINDING-M1-M8.md) | IMPLEMENTATION | `COMPUTATIONALLY_CHECKED` | E0 | 4 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0034](nodes/TFQ-0034.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E1 | 4 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0148](nodes/TFQ-0148.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 4 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [FQ-DISCRETE-TIME-STONE-AMBIGUITY](nodes/FQ-DISCRETE-TIME-STONE-AMBIGUITY.md) | FINITE_QM_DYNAMICS | `COMPUTATIONALLY_CHECKED` | E3 | 3 | 2 in-repo Rust or Python symbol(s) cited, none a test |
| [FQ-U1-TRANSPORT-N-TORSION](nodes/FQ-U1-TRANSPORT-N-TORSION.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 3 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0035](nodes/TFQ-0035.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E1 | 3 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0149](nodes/TFQ-0149.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 3 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0172](nodes/TFQ-0172.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 3 | 4 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0176](nodes/TFQ-0176.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 3 | 2 in-repo Rust or Python symbol(s) cited, none a test |
| [CAW-PAPER-EXAMPLES-HARMONIC-CLASS](nodes/CAW-PAPER-EXAMPLES-HARMONIC-CLASS.md) | CONTINUUM_INTERFACE | `COMPUTATIONALLY_CHECKED` | E1 | 2 | 2 in-repo Rust or Python symbol(s) cited, none a test |
| [DFM-BPHZ-SECTOR-KERNEL](nodes/DFM-BPHZ-SECTOR-KERNEL.md) | DRESSING_FIELD | `COMPUTATIONALLY_CHECKED` | E2 | 2 | 2 in-repo Rust or Python symbol(s) cited, none a test |
| [DFM-TREE-CHANGE-GLZ-SYMANZIK-U](nodes/DFM-TREE-CHANGE-GLZ-SYMANZIK-U.md) | DRESSING_FIELD | `COMPUTATIONALLY_CHECKED` | E2 | 2 | 3 in-repo Rust or Python symbol(s) cited, none a test |
| [FQ-TRACE-ZERO-DUALITY-K23](nodes/FQ-TRACE-ZERO-DUALITY-K23.md) | FINITE_QM_CORE | `COMPUTATIONALLY_CHECKED` | E3 | 2 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [L1-QM020-THM6-P1-SCOPE-FENCE](nodes/L1-QM020-THM6-P1-SCOPE-FENCE.md) | L1_TO_L2 | `COMPUTATIONALLY_CHECKED` | E3 | 2 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0036](nodes/TFQ-0036.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E1 | 2 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0045](nodes/TFQ-0045.md) | FINITE_TOPOLOGICAL | `COMPUTATIONALLY_CHECKED` | E0 | 2 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0049](nodes/TFQ-0049.md) | FINITE_TOPOLOGICAL | `COMPUTATIONALLY_CHECKED` | E1 | 2 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0134](nodes/TFQ-0134.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 2 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0150](nodes/TFQ-0150.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 2 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0189](nodes/TFQ-0189.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 2 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM032-FINITE-FEYNMAN-SHADOW](nodes/DS-QM032-FINITE-FEYNMAN-SHADOW.md) | FINITE_QM_DYNAMICS | `COMPUTATIONALLY_CHECKED` | E3 | 1 | 2 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM093-QUANTUM-COCHAIN-D1D0-ZERO](nodes/DS-QM093-QUANTUM-COCHAIN-D1D0-ZERO.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 1 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [FQ-BELL-RATIONAL-VIOLATION-14-5](nodes/FQ-BELL-RATIONAL-VIOLATION-14-5.md) | FINITE_QM_CORE | `COMPUTATIONALLY_CHECKED` | E3 | 1 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [FQ-BUSCH-EFFECT-FRAME](nodes/FQ-BUSCH-EFFECT-FRAME.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 1 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [GP-GAP-EXACT-DUALITY](nodes/GP-GAP-EXACT-DUALITY.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 1 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [L1-QM020-THM7-REPRESENTATION-CAPACITY](nodes/L1-QM020-THM7-REPRESENTATION-CAPACITY.md) | L1_TO_L2 | `COMPUTATIONALLY_CHECKED` | E3 | 1 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [L1-QM122-BORN-PAIRING-NONUNIQUE](nodes/L1-QM122-BORN-PAIRING-NONUNIQUE.md) | L1_TO_L2 | `COMPUTATIONALLY_CHECKED` | E3 | 1 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [MUB6-PRODUCT-TRIPLE-LOWER-BOUND](nodes/MUB6-PRODUCT-TRIPLE-LOWER-BOUND.md) | MUTUALLY_UNBIASED_BASES | `COMPUTATIONALLY_CHECKED` | E2 | 1 | 2 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0037](nodes/TFQ-0037.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E1 | 1 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0046](nodes/TFQ-0046.md) | FINITE_TOPOLOGICAL | `COMPUTATIONALLY_CHECKED` | E1 | 1 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0138](nodes/TFQ-0138.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 1 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0140](nodes/TFQ-0140.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 1 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0151](nodes/TFQ-0151.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 1 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0155](nodes/TFQ-0155.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 1 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0160](nodes/TFQ-0160.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 1 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0193](nodes/TFQ-0193.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 1 | 5 in-repo Rust or Python symbol(s) cited, none a test |
| [AUTHF-DTM0-FIXTURES](nodes/AUTHF-DTM0-FIXTURES.md) | COMPUTATION | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [AUTHF-DTM1-MALFORMED-CODES](nodes/AUTHF-DTM1-MALFORMED-CODES.md) | COMPUTATION | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [AUTHF-REPLAY-SUBSTITUTIONS](nodes/AUTHF-REPLAY-SUBSTITUTIONS.md) | COMPUTATION | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM032-CONTINUUM-LIMIT-CONDITIONAL](nodes/DS-QM032-CONTINUUM-LIMIT-CONDITIONAL.md) | FINITE_QM_DYNAMICS | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 3 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM040-GAUSSINT-LAMBDA-COMMUTATOR-WITNESS](nodes/DS-QM040-GAUSSINT-LAMBDA-COMMUTATOR-WITNESS.md) | FINITE_QM_DYNAMICS | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM064-074-083-ANNEX-REDIRECT-ROWS](nodes/DS-QM064-074-083-ANNEX-REDIRECT-ROWS.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM080-IMPORT-FREE-TRACE-NORM-CORE](nodes/DS-QM080-IMPORT-FREE-TRACE-NORM-CORE.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM093-SURVIVAL-THEOREM](nodes/DS-QM093-SURVIVAL-THEOREM.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM094-EVERETT-RELATIVE-STATE-CONTACT](nodes/DS-QM094-EVERETT-RELATIVE-STATE-CONTACT.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM206-BOUNDARY-SYNTHESIS](nodes/DS-QM206-BOUNDARY-SYNTHESIS.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [DS-QM207-211-FIVE-IMPORT-CASCADE](nodes/DS-QM207-211-FIVE-IMPORT-CASCADE.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [FQ-EVERETT-RATIONAL-SECTOR-BOUNDARY](nodes/FQ-EVERETT-RATIONAL-SECTOR-BOUNDARY.md) | FINITE_QM_DYNAMICS | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [FQ-IMPL-PAIRING-AUDIT](nodes/FQ-IMPL-PAIRING-AUDIT.md) | IMPLEMENTATION | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [FQ-PHASE-BLIND-DESCENT-ZERO-RETAINED](nodes/FQ-PHASE-BLIND-DESCENT-ZERO-RETAINED.md) | FINITE_QM_CORE | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [FQ-QM207-231-FINITE-MAP-CONTROLS](nodes/FQ-QM207-231-FINITE-MAP-CONTROLS.md) | FINITE_QM_STRUCTURE | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [FQ-TSIRELSON-SOS-Q-SQRT2](nodes/FQ-TSIRELSON-SOS-Q-SQRT2.md) | FINITE_QM_CORE | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [L1-OPERATOR-LIFT-TRACE-EMBED-013](nodes/L1-OPERATOR-LIFT-TRACE-EMBED-013.md) | L1_TO_L2 | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [L1-QM003-C17-COMPOSABLE-FACTORIZATION](nodes/L1-QM003-C17-COMPOSABLE-FACTORIZATION.md) | L1_TO_L2 | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [L1-QM020-THM3-ROW-SPARSITY](nodes/L1-QM020-THM3-ROW-SPARSITY.md) | L1_TO_L2 | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [L1-QM020-THM5-PHASE-AVERAGED-SHADOW](nodes/L1-QM020-THM5-PHASE-AVERAGED-SHADOW.md) | L1_TO_L2 | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [L1-QM121-LADDER-RUNGS-2-6](nodes/L1-QM121-LADDER-RUNGS-2-6.md) | L1_TO_L2 | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [MUB6-SZOLLOSI-FULLBOX-UNRESOLVED](nodes/MUB6-SZOLLOSI-FULLBOX-UNRESOLVED.md) | MUTUALLY_UNBIASED_BASES | `COMPUTATIONALLY_CHECKED` | E3 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [MUB6-SZOLLOSI-SPECIAL-POINT-PAIRS](nodes/MUB6-SZOLLOSI-SPECIAL-POINT-PAIRS.md) | MUTUALLY_UNBIASED_BASES | `COMPUTATIONALLY_CHECKED` | E2 | 0 | 2 in-repo Rust or Python symbol(s) cited, none a test |
| [PGW-BOUNDED-TIE-CENSUS](nodes/PGW-BOUNDED-TIE-CENSUS.md) | GENESIS | `COMPUTATIONALLY_CHECKED` | E0 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [PGW-BRANCH-TREES-AND-ROLES](nodes/PGW-BRANCH-TREES-AND-ROLES.md) | GENESIS | `COMPUTATIONALLY_CHECKED` | E0 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [PGW-PFP-C4-CERTIFICATE](nodes/PGW-PFP-C4-CERTIFICATE.md) | IMPLEMENTATION | `COMPUTATIONALLY_CHECKED` | E0 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0041](nodes/TFQ-0041.md) | FINITE_QCD | `COMPUTATIONALLY_CHECKED` | E0 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0047](nodes/TFQ-0047.md) | FINITE_TOPOLOGICAL | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0051](nodes/TFQ-0051.md) | FINITE_TOPOLOGICAL | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0128](nodes/TFQ-0128.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0130](nodes/TFQ-0130.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0132](nodes/TFQ-0132.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0135](nodes/TFQ-0135.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0136](nodes/TFQ-0136.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0139](nodes/TFQ-0139.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0141](nodes/TFQ-0141.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0142](nodes/TFQ-0142.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0143](nodes/TFQ-0143.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0145](nodes/TFQ-0145.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0152](nodes/TFQ-0152.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0153](nodes/TFQ-0153.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0156](nodes/TFQ-0156.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0157](nodes/TFQ-0157.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0158](nodes/TFQ-0158.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0159](nodes/TFQ-0159.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0161](nodes/TFQ-0161.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0162](nodes/TFQ-0162.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 2 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0163](nodes/TFQ-0163.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0164](nodes/TFQ-0164.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0165](nodes/TFQ-0165.md) | IMPLEMENTATION_CORE | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0168](nodes/TFQ-0168.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 3 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0169](nodes/TFQ-0169.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0170](nodes/TFQ-0170.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 3 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0173](nodes/TFQ-0173.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 2 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0174](nodes/TFQ-0174.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 5 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0175](nodes/TFQ-0175.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0178](nodes/TFQ-0178.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 2 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0180](nodes/TFQ-0180.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0182](nodes/TFQ-0182.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 3 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0187](nodes/TFQ-0187.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 1 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0190](nodes/TFQ-0190.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E0 | 0 | 0 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0194](nodes/TFQ-0194.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 3 in-repo Rust or Python symbol(s) cited, none a test |
| [TFQ-0196](nodes/TFQ-0196.md) | IMPLEMENTATION_SIBLING | `COMPUTATIONALLY_CHECKED` | E1 | 0 | 5 in-repo Rust or Python symbol(s) cited, none a test |

## `proved_prose_no_in_repo_document` (11)

PROVED_PROSE with no in-repo source document cited. Ordered by downstream nodes, most first.

| Node | Stage | Status | Grade | Downstream | Detail |
|---|---|---|---|---|---|
| [OPS-NCF-LHV-EQUIVALENCE](nodes/OPS-NCF-LHV-EQUIVALENCE.md) | OBSERVER_PRESHEAF | `PROVED_PROSE` | E1 | 16 | no in-repo non-generated document among the counted sources |
| [OPS-STRONG-CONTEXTUALITY-NCF-ZERO](nodes/OPS-STRONG-CONTEXTUALITY-NCF-ZERO.md) | OBSERVER_PRESHEAF | `PROVED_PROSE` | E1 | 7 | no in-repo non-generated document among the counted sources |
| [OPS-MAXIMAL-COVER-DESCENT](nodes/OPS-MAXIMAL-COVER-DESCENT.md) | OBSERVER_PRESHEAF | `PROVED_PROSE` | E1 | 4 | no in-repo non-generated document among the counted sources |
| [OPS-CECH-COBOUNDARY](nodes/OPS-CECH-COBOUNDARY.md) | OBSERVER_PRESHEAF | `PROVED_PROSE` | E1 | 3 | no in-repo non-generated document among the counted sources |
| [OPS-NGE-NOT-CONTEXTUALITY](nodes/OPS-NGE-NOT-CONTEXTUALITY.md) | OBSERVER_PRESHEAF | `PROVED_PROSE` | E0 | 0 | no in-repo non-generated document among the counted sources |
| [OPS-UNDERDETERMINATION](nodes/OPS-UNDERDETERMINATION.md) | OBSERVER_PRESHEAF | `PROVED_PROSE` | E1 | 0 | no in-repo non-generated document among the counted sources |
| [OPS-ZERO-COCYCLE-BLIND](nodes/OPS-ZERO-COCYCLE-BLIND.md) | OBSERVER_PRESHEAF | `PROVED_PROSE` | E0 | 0 | no in-repo non-generated document among the counted sources |
| [PGW-SN-E18-L1-TIES-L2-CENTER](nodes/PGW-SN-E18-L1-TIES-L2-CENTER.md) | MSSN_SN | `PROVED_PROSE` | E0 | 0 | no in-repo non-generated document among the counted sources |
| [PGW-SN-E19-TORSION-ERASED-OVER-Q](nodes/PGW-SN-E19-TORSION-ERASED-OVER-Q.md) | MSSN_SN | `PROVED_PROSE` | E0 | 0 | no in-repo non-generated document among the counted sources |
| [PGW-SN-E20-OBSERVER-COMPLETION](nodes/PGW-SN-E20-OBSERVER-COMPLETION.md) | MSSN_SN | `PROVED_PROSE` | E0 | 0 | no in-repo non-generated document among the counted sources |
| [PGW-SN-E21-REPAIR-RANK](nodes/PGW-SN-E21-REPAIR-RANK.md) | MSSN_SN | `PROVED_PROSE` | E0 | 0 | no in-repo non-generated document among the counted sources |

## `broken_reference` (1)

A cited in-repo path or symbol cannot be found in this checkout. Ordered by downstream nodes, most first.

| Node | Stage | Status | Grade | Downstream | Detail |
|---|---|---|---|---|---|
| [TFQ-0376](nodes/TFQ-0376.md) | PREGENESIS | `OPEN` | E3 | 0 | symbol CombinatoricsError::violated_invariant not found in code/rust/src/engine/engine_combinatorics/src/enumeration.rs |

## `receipt_names_uncited_module` (11)

A replay receipt names this node for a Lean module that the node does not cite itself (a citation gap; the module is counted as evidence). Ordered by downstream nodes, most first.

| Node | Stage | Status | Grade | Downstream | Detail |
|---|---|---|---|---|---|
| [PG-INERT-DIAMOND](nodes/PG-INERT-DIAMOND.md) | PREGENESIS | `DEFINITION` | E3 | 898 | a replay receipt names this node for lean4/InertDiamond.lean, but the node's lean, rust and source fields do not cite it |
| [PG-SIX-OPERATIONS](nodes/PG-SIX-OPERATIONS.md) | PREGENESIS | `DEFINITION` | E3 | 874 | a replay receipt names this node for lean4/SixOperations.lean, but the node's lean, rust and source fields do not cite it |
| [PG-WDP-GENESIS-BRIDGE-OBLIGATIONS](nodes/PG-WDP-GENESIS-BRIDGE-OBLIGATIONS.md) | WDP | `PROVED_LEAN` | E3 | 589 | a replay receipt names this node for lean4/WdpBridgeObligations.lean, but the node's lean, rust and source fields do not cite it |
| [PG-PRIMDIFF-AXIOMS](nodes/PG-PRIMDIFF-AXIOMS.md) | PREGENESIS | `DEFINITION` | E3 | 584 | a replay receipt names this node for lean4/PrimdiffAxioms.lean, but the node's lean, rust and source fields do not cite it |
| [PG-WDP-DEGREE1-WINDOW](nodes/PG-WDP-DEGREE1-WINDOW.md) | WDP | `DEFINITION` | E3 | 583 | a replay receipt names this node for lean4/WdpDegree1Window.lean, but the node's lean, rust and source fields do not cite it |
| [L1-RESIDUAL-SECTOR-WEIGHTS-DECLARED](nodes/L1-RESIDUAL-SECTOR-WEIGHTS-DECLARED.md) | L1_TO_L2 | `PROVED_LEAN` | E3 | 515 | a replay receipt names this node for lean4/ResidualSectorWeights.lean, but the node's lean, rust and source fields do not cite it |
| [PG-ROOT-DIFF-STRUCTURE](nodes/PG-ROOT-DIFF-STRUCTURE.md) | PREGENESIS | `ADMITTED_PRIMITIVE` | E3 | 310 | a replay receipt names this node for lean4/RootDiffStructure.lean, but the node's lean, rust and source fields do not cite it |
| [FSP-WILSON-DIRAC-GAMMA5](nodes/FSP-WILSON-DIRAC-GAMMA5.md) | FERMION_SIGN | `IMPORTED_ASSUMPTION` | E3 | 22 | a replay receipt names this node for fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignWilsonDiracGamma5.lean, but the node's lean, rust and source fields do not cite it |
| [L1-WDP-REALIFICATION-J](nodes/L1-WDP-REALIFICATION-J.md) | L1_TO_L2 | `DEFINITION` | E3 | 6 | a replay receipt names this node for lean4/RealificationJ.lean, but the node's lean, rust and source fields do not cite it |
| [L1-U1-SELECTOR-OTHER-SEGMENT](nodes/L1-U1-SELECTOR-OTHER-SEGMENT.md) | L1_TO_L2 | `OPEN` | E3 | 0 | a replay receipt names this node for lean4/U1SelectorSegment.lean, but the node's lean, rust and source fields do not cite it |
| [PG-WDP-DIAGNOSTIC-NOT-ROUTING](nodes/PG-WDP-DIAGNOSTIC-NOT-ROUTING.md) | WDP | `DEFINITION` | E3 | 0 | a replay receipt names this node for lean4/WdpDiagnosticRouting.lean, but the node's lean, rust and source fields do not cite it |


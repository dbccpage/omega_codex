---
id: "DER-250"
code: "PRIMITIVE-PASSAGE-FOUR-GATE-OBSTRUCTION-AND-STEP"
title: "Primitive Passage: Four Independent Obstruction Gates, Reachable Gate Dependence, and the Guarded Passage Step"
stage: "08_succession"
spine_rung: 3
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
dag_layer: "1_MINIMAL_CHAIN_CORE"
lean_module: "WitnessedDifference.PrimitivePassage"
lean_file: "fm/lean/WitnessedDifference/PrimitivePassage.lean"
receipt: "dag/derivations/08_succession/evidence/lean_receipts/wdp_primitive_passage_verification.json"
parents:
  - "OWE-01"
  - "OWE-02"
  - "OWE-04"
  - "DER-01"
children:
  - "DER-86"
rust_checks:
  - "code/rust/checks/checks_g02/src/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g08/tests/test_primitive_passage_mutations.rs"
ledger_rows:
  - "N03"
  - "N04"
  - "N08"
  - "N12"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-250: Primitive Passage: Four Independent Obstruction Gates, Reachable Gate Dependence, and the Guarded Passage Step

## §1. Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), FIXTURE (a decided finite instance), COMPUTED (a finite enumeration recorded in the node, bounded as stated), OWED (no Lean statement is carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

Layers: formal distinction for the gates; operational specification for the step. No performed
witnessing.

Carrier: a passage state `PState` has nine stores (`occ`, `asserted`, `wit`, `prot`, `obs`,
`budget`, `licensed`, `refusals`, `halted`) and is changed by eleven events (`admitOcc`,
`assertWit`, `admitWit`, `protect`, `declareObs`, `refineCol`, `addCol`, `refuse`, `setBudget`,
`setLicense`, `halt`) through a total `step`; `replayP` replays a history; `genesisP` is the
empty, licensed, pre-observational start.

Obstruction. A pair `(i, j)` is actively obstructed, `obstP s i j`, when four Boolean gates hold:

    obstP s i j = retainedP s i j && protectedP s i j && declaredP s && zeroDeclP s i j

(1) the pair is retained in `wit`; (2) it is protected; (3) an observation is declared; (4) the
declared observation does not separate the pair.

In plain English:

1. The four gates are independent over arbitrary states: for each gate, the other three entail
   neither that gate nor obstruction.
2. On states reachable from genesis one dependence appears: protected implies retained. So gate 1
   independence holds over arbitrary states only; the other three hold over reachable states with
   explicit histories.
3. The step is guarded: retention and assertion are append-only, the asserted relation of a
   reachable state is irreflexive, a proposal is not an execution, an executed separating column
   removes the obstruction, refusal is an inert record and halt is absorbing.
4. Two-rule statement: at an obstructed pair with distinct endpoints, either a same-level repair
   exists, or every accepted same-level refinement fails to separate the pair while an extension
   column is proposed.

## §2. Derivation

Factoring. `zeroP_cons`, `obstP_factors`, `obst_of_gates`, `gates_of_obst`,
`obstP_reads_three_stores` (obstruction reads only `wit`, `prot`, `obs`).

The observation gates. `undeclared_gates`: with `obs = none`, gate 3 is false and gate 4 is true
(the `none => true` convention for gate 4). `obs_gates_not_both_false`, so not all sixteen
valuations of the gates occur. `strict_gate_entails_declared` (the alternative gate 4, false
before declaration, would entail gate 3). `obst_requires_observation`: a pre-observational state
obstructs nothing; this unfolds the declared `none => false` policy. `obst_agrees_when_declared`,
`obst_policies_agree_when_declared`, and `obst_policies_differ`: the rival empty-observer reading
`obstEmptyObs` differs from `obstP` at one named state.

Independence. `obst_conditions_independent` is the witness table (four states each failing
exactly one gate and not obstructed, and a fifth passing all four and obstructed). `gate_zero_independent`, `gate_declared_independent`,
`gate_protection_independent`, `gate_retention_independent`: each is a pair of negated
implications over all states.

Reachable states. `replay_append`. Invariants by induction over histories from `genesisP`:
`asserted_offdiag_step`, `asserted_offdiag`; `retained_sub_asserted_step`, `retained_sub_asserted`;
`protected_sub_retained_step`, `protected_sub_retained`. Hence
`retention_gate_entailed_on_reachable`. `reach_witnesses` gives explicit histories for the
witness states, and `gate_zero_independent_reachable`, `gate_declared_independent_reachable`,
`gate_protection_independent_reachable` restate three independences over reachable states.
`asserted_irrefl` uses `PrimitiveDifference.Irrefl` (DER-01).

Step conventions. `step_of_disabled`: a disabled event is an inert identity.
`availability_invisible_in_step`: an enabled and a disabled event can both leave a state
unchanged, so availability is not readable from `step`. `retention_persists`,
`assertion_persists`, `retention_requires_assertion`, `kernel_enters_preretained`,
`retention_not_free`, `retention_completes`, `witness_no_protection`.

Columns. `sepCol_irrefl`, `sepCol_symm`, `sepCol_trans`; `zero_refl`, `zero_symm`, `zero_trans`
(not being separated by the declared columns is an equivalence). `menu_complete`,
`sepCol_singleton`.

Passage. `extension_always_available`: at an obstructed pair with `i != j` and `i` in bounds, the
singleton column `[i]` is an extension proposal. `repair_exhausted`: if the repair family is
empty, every accepted refinement (`refineOk`) fails to separate the pair. `two_rule` joins them.
`proposal_not_execution` (unlicensed `addCol` is the identity), `budget_gates_execution` (zero
budget likewise), `extension_resolves` (a licensed, budgeted, accepted separating column gives
`obstP = false` afterwards). `refusal_object_inert`, `refusal_not_terminal`, `step_halted`,
`terminal_absorbing`. Next-family bookkeeping: `nextFamilyP_stop`, `obstructed_mem`,
`nextFamilyP_nonempty`, `nextFamilyP_complete_repair`, `nextFamilyP_complete_ext`. Fixtures:
`refine_fixture`, `unlicensed_fixture`.

## §3. Lean Correspondence

Module `WitnessedDifference.PrimitivePassage` in `fm/lean/WitnessedDifference/PrimitivePassage.lean`, receipt `dag/derivations/08_succession/evidence/lean_receipts/wdp_primitive_passage_verification.json`: 64 theorems, axiom tally Quot.sound, propext: 64. The receipt lists only `propext` and `Quot.sound` as allowed axioms; its recorded source hash matches the file on disk. This paper read the receipt and the source; it did not rebuild the module.

All 64 theorems of the receipt are bound to this node. Every name below was checked against a `theorem` declaration in the source file:

`zeroP_cons`, `obstP_factors`, `obst_of_gates`, `gates_of_obst`, `obstP_reads_three_stores`, `undeclared_gates`, `obs_gates_not_both_false`, `strict_gate_entails_declared`, `obst_requires_observation`, `obst_agrees_when_declared`, `obst_policies_agree_when_declared`, `obst_policies_differ`, `obst_conditions_independent`, `gate_zero_independent`, `gate_declared_independent`, `gate_protection_independent`, `gate_retention_independent`, `replay_append`, `step_of_disabled`, `availability_invisible_in_step`, `retention_persists`, `assertion_persists`, `retention_requires_assertion`, `asserted_offdiag_step`, `asserted_offdiag`, `retained_sub_asserted_step`, `retained_sub_asserted`, `protected_sub_retained_step`, `protected_sub_retained`, `retention_gate_entailed_on_reachable`, `reach_witnesses`, `gate_zero_independent_reachable`, `gate_declared_independent_reachable`, `gate_protection_independent_reachable`, `asserted_irrefl`, `kernel_enters_preretained`, `retention_not_free`, `retention_completes`, `witness_no_protection`, `sepCol_irrefl`, `sepCol_symm`, `sepCol_trans`, `zero_refl`, `zero_symm`, `zero_trans`, `menu_complete`, `sepCol_singleton`, `extension_always_available`, `repair_exhausted`, `two_rule`, `proposal_not_execution`, `budget_gates_execution`, `refusal_object_inert`, `refusal_not_terminal`, `step_halted`, `terminal_absorbing`, `extension_resolves`, `nextFamilyP_stop`, `obstructed_mem`, `nextFamilyP_nonempty`, `nextFamilyP_complete_repair`, `nextFamilyP_complete_ext`, `refine_fixture`, `unlicensed_fixture`.

Python checks named by the node (not run by this paper): `scripts/check_primitive_difference.py`, `tests/test_primitive_passage_mutations.py`.

Rust counterpart: none is named by the node and none was found under `code/rust/src` for this id.

## §4. Admissions and Neighbours

Admissions named by the DAG node: `S0_lean_core_host`, `S1_off_diagonal_pair_witness`, `M3_step_history_dynamics`.

Edges:

- from `OWE-01` (requires_admission): PrimitivePassage requires Lean core host S0_lean_core_host.
- from `OWE-02` (requires_admission): PrimitivePassage requires the off-diagonal assertion guard S1_off_diagonal_pair_witness (wfPair).
- from `OWE-04` (requires_admission): PrimitivePassage requires step history dynamics M3_step_history_dynamics (step, replayP).
- from `DER-01` (derives): PrimitivePassage imports PrimitiveDifference and uses Irrefl in asserted_irrefl.
- to `DER-86` (motivates_bridge): docs/occurrence_ladder.md cites PrimitivePassage:retention_persists and refineOk as legacy sources of invariant_run/log_mem_persists and guarded_run_retains_observable; both now resolve to declarations in this module. Not imported by OccurrenceLadder.

## §5. Source Provenance and Differences

Recorded in the node: core-only reconstruction of the archived 19L57G1@45bb098
`lean4/Derivation/PrimitivePassage.lean`, held in this repository at
`atlas/finite_obstruction_calculus/genesis/lean4/Derivation/PrimitivePassage.lean`, with
TFQM@127b151 `code/rust/src/wdp/genesis_passage.rs` and `genesis_carrier.rs` and PFP@8050c66
`code/rust/tests/core_wdp/genesis_passage_parity.rs` named as executable twins. Note the 19L57G1
revision here (45bb098) differs from the one used by the other rung 3 nodes (217130a); both are as
recorded in their nodes.

Difference recorded in the node: the disabled-event convention. Here a disabled event is an inert
identity; on the TFQM carrier a disabled event is unavailable.

## §6. Limits and What Is Not Claimed

- Admissions named in the node: Lean core host; step-history dynamics; the off-diagonal assertion
  guard (`S1_off_diagonal_pair_witness`, `wfPair`); the list carrier; the `none => false`
  obstruction policy; the `none => true` gate 4 convention; the inert-identity convention;
  `DecidableEq` on `Nat`, pairs and lists.
- The step is specified, not performed, and it is supplied. `extension_always_available` says a
  proposal exists; `proposal_not_execution` says that is not an execution. Nothing derives that
  the passage is taken.
- No minimum is claimed.
- OPEN/OWED (node): the behavioural quotient of the bounded carrier, the Rust resource bounds, the
  thirteen-arrow station chain.
- The legacy Rust twins are named, not ported: no Rust file under `code/rust/src` names this node.
- Independence of gate 1 is over arbitrary states only (`retention_gate_entailed_on_reachable`).

## §7. Discrepancies

None found between the DAG statement and the Lean source for the statements read.

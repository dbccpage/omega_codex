# PG-COLLAPSE-BARRIER

Stage: [PREGENESIS](../stages/PREGENESIS.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> If two data have equal profiles (a collapsed observation quotient), no function of the quotient separates them; separation needs an added instance or tag outside the quotient.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 14
- distinct cited Lean declarations covered by a current replay receipt: 14
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Choice and existence of the added tag for the actual inscription strings \<a\>, \<ab\>, \<aa\> of the Pre-Genesis paper under the supplied decoder; the empty-alphabet case (empty X) and Z empty are native conventions, not kernel theorems.

## Source status

Proposition 1 - separation cannot be recovered from a collapsed quotient

## Review

- PFP review: [dag/derivations/evidence/results/PG-COLLAPSE-BARRIER/reviews/20261021_batch01a_audit/delivery_review_result.json](../../../../../../dag/derivations/evidence/results/PG-COLLAPSE-BARRIER/reviews/20261021_batch01a_audit/delivery_review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `caveat_added`; prior status `PROVED_LEAN`; qualifies for E4: yes.
  - narrowest claim: For maps p : X -\> Y and s : X -\> Z, no function of p reproduces s as soon as one fibre of p contains two points with different s values; with Z inhabited this is the only obstruction, and for finite X a nonempty tag alphabet of size k recovers s through (p, t) exactly when every fibre has at most k distinct s values.
  - does not support: Which tag or instance is added (the node does not select one, and the paper only exhibits predicates under a supplied decoder); the barrier for the inscription strings of the Pre-Genesis paper; infinite or non-function observation structures; universes above Type; any claim that an added tag exists in the physical or inscription regime; the source aggregate pg_collapse_barrier_protected_questions_and_l1_kkt_trace_embed, which is a bundle of fixed instances proved by rfl and decide.
  - next test: Confirm by exhaustive enumeration over the inscription strings \<a\>, \<ab\>, \<aa\> of the Pre-Genesis paper under the supplied decoder that the least tag alphabet equals the max-fibre value predicted by tag_alphabet_iff, and that the paper predicates "contains b" and "payload length \> 1" achieve it.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/CollapseBarrier.lean`

- file: [lean4/CollapseBarrier.lean](../../../../../../lean4/CollapseBarrier.lean)
- sha256 (`bytes`): `2e19515baccbf10fe7fb8b82c5c58490ba6808cd877924acdef7eb56606e7561`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/pfp_batch01_lean_replay.json (CollapseBarrier)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/pfp_batch01_lean_replay.json](../../../../../../evidence/lean_receipts/pfp_batch01_lean_replay.json) (module `CollapseBarrier`): recorded sha256 `2e19515baccbf10fe7fb8b82c5c58490ba6808cd877924acdef7eb56606e7561` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build CollapseBarrier`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `CollapseBarrier.barrier` | yes | yes | yes | none | `#print axioms CollapseBarrier.barrier` |
| `CollapseBarrier.factorsImage_iff` | yes | yes | yes | Classical.choice | `#print axioms CollapseBarrier.factorsImage_iff` |
| `CollapseBarrier.factors_iff_exact` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CollapseBarrier.factors_iff_exact` |
| `CollapseBarrier.factors_iff_fails_without_nonempty` | yes | yes | yes | none | `#print axioms CollapseBarrier.factors_iff_fails_without_nonempty` |
| `CollapseBarrier.factors_iff_of_nonempty` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CollapseBarrier.factors_iff_of_nonempty` |
| `CollapseBarrier.refine_separates` | yes | yes | yes | none | `#print axioms CollapseBarrier.refine_separates` |
| `CollapseBarrier.tag_alphabet_iff` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CollapseBarrier.tag_alphabet_iff` |
| `CollapseBarrier.tag_card_lower_bound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CollapseBarrier.tag_card_lower_bound` |
| `CollapseBarrier.tag_exists` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CollapseBarrier.tag_exists` |
| `CollapseBarrier.tag_separates` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CollapseBarrier.tag_separates` |
| `CollapseBarrier.two_point_no_factor` | yes | yes | yes | none | `#print axioms CollapseBarrier.two_point_no_factor` |
| `CollapseBarrier.two_point_one_bit` | yes | yes | yes | none | `#print axioms CollapseBarrier.two_point_one_bit` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.pg_collapse_barrier_protected_questions_and_l1_kkt_trace_embed` | yes | yes | yes | Quot.sound, propext | `#print axioms QuantumMechanics.DerivationDagQMClosure.pg_collapse_barrier_protected_questions_and_l1_kkt_trace_embed` |

- counts toward the grade: yes

### Lean: `lean4/Imported/PreGenesisToMssn/Paper.lean`

- file: [lean4/Imported/PreGenesisToMssn/Paper.lean](../../../../../../lean4/Imported/PreGenesisToMssn/Paper.lean)
- sha256 (`bytes`): `95b210aaa49b592cff7b6c3c53ec558b3e50cebaae659c3df48b25f5ef48c687`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_pregenesis.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_pregenesis.json) (module `Imported.PreGenesisToMssn.Paper`): recorded sha256 `95b210aaa49b592cff7b6c3c53ec558b3e50cebaae659c3df48b25f5ef48c687` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains lean4/Imported/PreGenesisToMssn/Paper.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `collapsed_observation_barrier` | yes | yes | yes | none | `#print axioms collapsed_observation_barrier` |

- counts toward the grade: yes

### Documents and data: `atlas/finite_obstruction_calculus/pregenesis_to_minimal_symbol_systems/paper.md`

- file: `atlas/finite_obstruction_calculus/pregenesis_to_minimal_symbol_systems/paper.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/01_pregenesis/tfq_0365_collapsed_observation_barrier.md`

- file: [dag/derivations/01_pregenesis/tfq_0365_collapsed_observation_barrier.md](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/01_pregenesis/tfq_0365_collapsed_observation_barrier.md)
- sha256 (`lf-normalised`): `19337add10c74537a907847611e28ca15efba9d0468afa06986e16448bcfe7b8`
- generated view: listed, not counted
- cited in: record TFQ-0365
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche12_pg_l1_fq_gp_second_witness_certificates_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche5_full_dag_177_node_coverage_witness`

## Absences recorded by the TFQ records

- TFQ-0365 lean4: declaration obligation: collapsed_observation_barrier stays tied to equal profiles and does not invent a separating tag
- TFQ-0365 lean4: no local lean twin located for atlas/papers/finite_obstruction_calculus/pregenesis_to_minimal_symbol_systems/lean4/Paper.lean
- TFQ-0365 python: missing obligation: a counterexample beside preservation.refine where equal reports yield no separating function
- TFQ-0365 python: no local python twin located for atlas/papers/finite_obstruction_calculus/pregenesis_to_minimal_symbol_systems/code/preservation.py
- TFQ-0365 rust: missing obligation: a quotient-barrier check in crate pre_mssn_preservation
- TFQ-0365 rust: no local rust twin located for atlas/papers/finite_obstruction_calculus/pregenesis_to_minimal_symbol_systems/code/rust/src/main.rs

## Routes

Incoming (1):

- `PG-R-COLLAPSE` `DERIVED_LEAN`: [PG-GEN-SUPPLY-NO-OP](PG-GEN-SUPPLY-NO-OP.md) (PROVED_LEAN)

Outgoing (5):

- `PG-R-FIRST-SEPARATION` `DERIVED_LEAN`: [PG-GEN-COLLAPSE-AND-FIRST-SEPARATION](PG-GEN-COLLAPSE-AND-FIRST-SEPARATION.md) (PROVED_LEAN)
- `PG-R-HISTORY-CRITERION` `DERIVED_LEAN`: [PG-HISTORY-REPORT-CRITERION](PG-HISTORY-REPORT-CRITERION.md) (PROVED_LEAN)
- `PG-R-REFINE` `DERIVED_LEAN`: [PG-REFINE-SEPARATES](PG-REFINE-SEPARATES.md) (PROVED_LEAN)
- `PGW-R-FORCED-SEPARATION-LIFT-NOT-UNIQUE` `DERIVED_LEAN`: [PGW-FORCED-SEPARATION-LIFT-NOT-UNIQUE](PGW-FORCED-SEPARATION-LIFT-NOT-UNIQUE.md) (PROVED_LEAN)
- `PGW-R-REPLAY-NECESSITY` `DERIVED_LEAN`: [PGW-REPLAY-NECESSITY](PGW-REPLAY-NECESSITY.md) (PROVED_LEAN)

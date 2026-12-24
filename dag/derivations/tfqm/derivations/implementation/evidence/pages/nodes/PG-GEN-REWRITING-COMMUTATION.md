# PG-GEN-REWRITING-COMMUTATION

Stage: [GENESIS](../stages/GENESIS.md). Status: `PROVED_LEAN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Changes commute with injective rewriting of terms (Step.rename, Reach.rename, fewest_changes_every_writing_A/B for O3), and asserted obstructions persist across multi-step ReachNoRemove sequences (obstruction_persists_reach for O6).

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 7
- cited Lean, Rust or Python symbols found in their in-repo files: 28
- distinct cited Lean declarations covered by a current replay receipt: 28
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

General source step/history rewriting, exact costs and wire transports for injective natural term writings, and multi-step tracked obstruction persistence now compile via an explicit compatibility proof port. The original Second/Rename remains unchanged and fails its old proof scripts; no finite permutation census is promoted into the general result.

## Source status

O3 and O6 MECHANIZED in Second/Rename.lean and DerivationDagQMClosure.lean (pg_gen_rewriting_commutation_and_obstruction_persistence)

## Review

- PFP review: [dag/derivations/evidence/results/PG-GEN-REWRITING-COMMUTATION/reviews/20261019_genesis_impl_audit/final_delivery_review_result.json](../../../../../../dag/derivations/evidence/results/PG-GEN-REWRITING-COMMUTATION/reviews/20261019_genesis_impl_audit/final_delivery_review_result.json); file present and sha256 matches the node's record: yes; verdict `reviewed_with_targeted_native_integration`; scope effect `caveat_added`; prior status `PROVED_LEAN`; qualifies for E4: yes.
  - narrowest claim: Full six-permutation merge squares and legality invariance are exact; general injective merge rewriting and map composition are kernel checked.
  - does not support: Prove source Step/ReachNoRemove and cost-potential transports for all term writings and the multi-step obstruction persistence theorem. Do not promote a finite permutation test into that source-wide result.
  - next test: Prove source Step/ReachNoRemove and cost-potential transports for all term writings and the multi-step obstruction persistence theorem. Do not promote a finite permutation test into that source-wide result.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean, node.source
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.pg_gen_rewriting_commutation_and_obstruction_persistence` | yes | yes | yes | none | `#print axioms QuantumMechanics.DerivationDagQMClosure.pg_gen_rewriting_commutation_and_obstruction_persistence` |

- counts toward the grade: yes

### Lean: `lean4/GenesisOngoingRefinement.lean`

- file: [lean4/GenesisOngoingRefinement.lean](../../../../../../lean4/GenesisOngoingRefinement.lean)
- sha256 (`bytes`): `8efdfb4d1fc45ff8803ba9e76d2f6d66d4213e4e82de5a0c9a8fdf906829ae76`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_pg-gen-ongoing-fewest-changes_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_pg-gen-ongoing-fewest-changes_lean_replay.json) (module `GenesisOngoingRefinement`): recorded sha256 `8efdfb4d1fc45ff8803ba9e76d2f6d66d4213e4e82de5a0c9a8fdf906829ae76` matches the current file; exit code 0; Lean Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc); Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/genesis_merged_20261023_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/genesis_merged_20261023_lean_replay.json) (module `GenesisOngoingRefinement`): recorded sha256 `8efdfb4d1fc45ff8803ba9e76d2f6d66d4213e4e82de5a0c9a8fdf906829ae76` matches the current file; exit code 0; Lean Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc); Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build GenesisOngoingRefinement`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `GenesisOngoingRefinement.decode_rename` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms GenesisOngoingRefinement.decode_rename` |
| `GenesisOngoingRefinement.renaming_costs` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms GenesisOngoingRefinement.renaming_costs` |
| `GenesisOngoingRefinement.source_reach_rename` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms GenesisOngoingRefinement.source_reach_rename` |
| `GenesisOngoingRefinement.source_step_rename` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms GenesisOngoingRefinement.source_step_rename` |
| `GenesisOngoingRefinement.tracked_obstruction_persists` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms GenesisOngoingRefinement.tracked_obstruction_persists` |
| `GenesisOngoingRefinement.wire_reach_rename` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms GenesisOngoingRefinement.wire_reach_rename` |

- counts toward the grade: yes

### Lean: `lean4/GenesisOngoingRename.lean`

- file: [lean4/GenesisOngoingRename.lean](../../../../../../lean4/GenesisOngoingRename.lean)
- sha256 (`bytes`): `971377d196cba3ab5b36d0dad1ff0f2ba9c951634c944f6607f6c344aeac5cc2`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/genesis_merged_20261023_lean_replay.json (GenesisOngoingRename)
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_pg-gen-ongoing-fewest-changes_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_pg-gen-ongoing-fewest-changes_lean_replay.json) (module `GenesisOngoingRename`): recorded sha256 `971377d196cba3ab5b36d0dad1ff0f2ba9c951634c944f6607f6c344aeac5cc2` matches the current file; exit code 0; Lean Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc); Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/genesis_merged_20261023_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/genesis_merged_20261023_lean_replay.json) (module `GenesisOngoingRename`): recorded sha256 `971377d196cba3ab5b36d0dad1ff0f2ba9c951634c944f6607f6c344aeac5cc2` matches the current file; exit code 0; Lean Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc); Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build GenesisOngoingRename`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `Seed.Second.Reach.rename` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Seed.Second.Reach.rename` |
| `Seed.Second.Reach3.rename` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Seed.Second.Reach3.rename` |
| `Seed.Second.ReachNoRemove.obstruction_persists` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Seed.Second.ReachNoRemove.obstruction_persists` |
| `Seed.Second.ReachNoRemove.pair_mem` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Seed.Second.ReachNoRemove.pair_mem` |
| `Seed.Second.ReachNoRemove.toReach` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Seed.Second.ReachNoRemove.toReach` |
| `Seed.Second.Step.rename` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Seed.Second.Step.rename` |
| `Seed.Second.Step3.rename` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Seed.Second.Step3.rename` |
| `Seed.Second.costA_rename` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Seed.Second.costA_rename` |
| `Seed.Second.costB_rename` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Seed.Second.costB_rename` |
| `Seed.Second.fewest_changes3_every_writing_A` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Seed.Second.fewest_changes3_every_writing_A` |
| `Seed.Second.fewest_changes3_every_writing_B` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Seed.Second.fewest_changes3_every_writing_B` |
| `Seed.Second.fewest_changes_every_writing_A` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Seed.Second.fewest_changes_every_writing_A` |
| `Seed.Second.fewest_changes_every_writing_B` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Seed.Second.fewest_changes_every_writing_B` |
| `Seed.Second.obstruction_persists_reach` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Seed.Second.obstruction_persists_reach` |
| `Seed.Second.rename_identify` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Seed.Second.rename_identify` |
| `Seed.Second.size_rename` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Seed.Second.size_rename` |

- counts toward the grade: yes

### Lean: `lean4/Imported/GenesisOngoing/Second/Carry.lean`

- file: [lean4/Imported/GenesisOngoing/Second/Carry.lean](../../../../../../lean4/Imported/GenesisOngoing/Second/Carry.lean)
- sha256 (`bytes`): `e31778a48b6eb0b107c9d640fe3a7a8319034891bad0b33d20bfa47a1e524b3d`
- cited in: node.lean
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json) (module `Imported.GenesisOngoing.Second.Carry`): recorded sha256 `e31778a48b6eb0b107c9d640fe3a7a8319034891bad0b33d20bfa47a1e524b3d` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains lean4/Imported/GenesisOngoing/Second/Carry.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `Reach3.obstruction_persists` | yes | yes | yes | module-level | `#print axioms Reach3.obstruction_persists` |

- counts toward the grade: yes

### Lean: `lean4/Imported/GenesisOngoing/Second/Rename.lean`

- file: [lean4/Imported/GenesisOngoing/Second/Rename.lean](../../../../../../lean4/Imported/GenesisOngoing/Second/Rename.lean)
- sha256 (`bytes`): `15b9ee2f013c435d04165316f095ebc34a1aa71dfacd502a27452415ceb06b71`
- cited in: node.lean, node.source
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/genesis_rename_compatibility_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/genesis_rename_compatibility_lean_replay.json) (module `Imported.GenesisOngoing.Second.Rename`): recorded sha256 `15b9ee2f013c435d04165316f095ebc34a1aa71dfacd502a27452415ceb06b71` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json](../../../../../../dag/derivations/evidence/lean_receipts/lean_replay_campaign_genesis.json) (module `Imported.GenesisOngoing.Second.Rename`): recorded sha256 `15b9ee2f013c435d04165316f095ebc34a1aa71dfacd502a27452415ceb06b71` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build   # the library that contains lean4/Imported/GenesisOngoing/Second/Rename.lean`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `Reach3.rename` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Reach3.rename` |
| `Step3.rename` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms Step3.rename` |
| `fewest_changes3_every_writing_A` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms fewest_changes3_every_writing_A` |
| `fewest_changes3_every_writing_B` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms fewest_changes3_every_writing_B` |

- counts toward the grade: yes

### Documents and data: `atlas/finite_obstruction_calculus/genesis_ongoing/paper/claim_ledger.md`

- file: `atlas/finite_obstruction_calculus/genesis_ongoing/paper/claim_ledger.md`
- resolution: `external_unresolved` (a path outside this repository; neither confirmed nor refuted here)
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivation_dag_operads.binding.yaml`

- file: [dag/derivation_dag_operads.binding.yaml](../../../../../../dag/derivation_dag_operads.binding.yaml)
- sha256 (`lf-normalised`): `06b1f1a5d5c3ce8352176b9f24625ddca34b9366d73cf88cc359dbadab5f878c`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/02_genesis/tfq_0390_rewriting_and_persistence_reconcile.md`

- file: [dag/derivations/02_genesis/tfq_0390_rewriting_and_persistence_reconcile.md](https://github.com/dbccpage/omega_codex/blob/52412a99c5edf0594aaa93114e18c3836c212245/dag/derivations/02_genesis/tfq_0390_rewriting_and_persistence_reconcile.md)
- sha256 (`lf-normalised`): `8b9a59d5ccd33e32941bfaf890f7f4f82437fdf8b7cd14d157986e0c76636fa4`
- generated view: listed, not counted
- cited in: record TFQ-0390
- counts toward the grade: no

### Documents and data: `dag/derivations/independent/pg-gen-ongoing-fewest-changes.md`

- file: [dag/derivations/independent/pg-gen-ongoing-fewest-changes.md](../../../../../../dag/derivations/independent/pg-gen-ongoing-fewest-changes.md)
- sha256 (`lf-normalised`): `7a3c0b747d97291cf969cdae28b57cb9324ba1ae7a99cfcf6eced5a9c9cbd8f8`
- cited in: node.source
- counts toward the grade: yes

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_genesis_rewriting_and_sameness_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche12_pg_l1_fq_gp_second_witness_certificates_witness`

## Absences recorded by the TFQ records

- TFQ-0390 lean4: declaration obligation: compare fewest_changes_every_writing_A and obstruction_persists_reach with ledger rows O3 and O6
- TFQ-0390 lean4: no local lean twin located for atlas/papers/finite_obstruction_calculus/genesis_ongoing/lean4/Second/Rename.lean
- TFQ-0390 python: missing obligation: a witness table under genesis_ongoing that cites rows O3 and O6 beside the Rename.lean declaration names without a status change
- TFQ-0390 rust: missing obligation: no Rust renaming module was listed for the ongoing package; do not invent one to close O3

## Routes

Incoming (1):

- `PG-R-REWRITING` `DERIVED_LEAN`: [PG-GEN-ONGOING-FEWEST-CHANGES](PG-GEN-ONGOING-FEWEST-CHANGES.md) (PROVED_LEAN)

Outgoing (4):

- `APP-R-AUTH-DTM0-FINITE-RULE-MACHINE` `DERIVED_PROSE`: [AUTH-DTM0-FINITE-RULE-MACHINE](AUTH-DTM0-FINITE-RULE-MACHINE.md) (DEFINITION)
- `APP-R-AUTHF-DTM0-RULE-MACHINE` `DERIVED_PROSE`: [AUTHF-DTM0-RULE-MACHINE](AUTHF-DTM0-RULE-MACHINE.md) (DEFINITION)
- `APP-R-COMP-C2-LETTER-RENAME-COMMUTES` `DERIVED_LEAN`: [COMP-C2-LETTER-RENAME-COMMUTES](COMP-C2-LETTER-RENAME-COMMUTES.md) (PROVED_LEAN)
- `APP-R-COMP-C2-STEP3-NOT-WORD-STEP` `GAP_NO_DERIVATION`: [COMP-C2-STEP3-NOT-WORD-STEP](COMP-C2-STEP3-NOT-WORD-STEP.md) (OPEN)

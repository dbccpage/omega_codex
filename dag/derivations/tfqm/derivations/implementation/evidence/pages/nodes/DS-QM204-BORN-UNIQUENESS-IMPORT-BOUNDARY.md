# DS-QM204-BORN-UNIQUENESS-IMPORT-BOUNDARY

Stage: [FINITE_QM_STRUCTURE](../stages/FINITE_QM_STRUCTURE.md). Status: `IMPORTED_ASSUMPTION`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Born-quadratic uniqueness (Gleason) is imported; L^p pairings for p != 2 are valid in L1 measure theory. The dedicated 204 slot is empty.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 15
- distinct cited Lean declarations covered by a current replay receipt: 15
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 1
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- Gleason-type uniqueness hypotheses (assumption)

## Bottleneck

Gleason uniqueness, frame-function, effect, continuity and dimension hypotheses, and L^p pairings in measure theory stay imported. The integer sum identity, the rotation identity, and the two splits of the pair (3, 4) are one finite case. Bare normalization does not select a quadratic pairing.

## Source status

QM_204 ledger: stub "Band slot reserved" (QM_204-C0); content carried by QM-210-C3 and QM206-C5 \[STANDARD\]

## Review

- PFP review: [dag/derivations/evidence/results/DS-QM204-BORN-UNIQUENESS-IMPORT-BOUNDARY/reviews/20261019_boundaries_audit/review_result.json](../../../../../../dag/derivations/evidence/results/DS-QM204-BORN-UNIQUENESS-IMPORT-BOUNDARY/reviews/20261019_boundaries_audit/review_result.json); file present and sha256 matches the node's record: yes; verdict `scoped_result_or_obstruction_reviewed`; scope effect `caveat_added`; prior status `IMPORTED_ASSUMPTION`; qualifies for E4: yes.
  - narrowest claim: Exact normalized alternative profiles, quadratic rotation identity and a genuine Born/quartic divergence are kernel/native checked on the declared rational carrier.
  - does not support: Supply frame-function/effect/continuity/dimension hypotheses and a uniqueness theorem. Bare normalization does not derive Born pairing.
  - next test: Supply frame-function/effect/continuity/dimension hypotheses and a uniqueness theorem. Bare normalization does not derive Born pairing.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/BornUniquenessIntegerSlice.lean`

- file: [lean4/BornUniquenessIntegerSlice.lean](../../../../../../lean4/BornUniquenessIntegerSlice.lean)
- sha256 (`bytes`): `b864a81a1b53f2fbd8c94d77ee31217f7b487fec0470f158d1c79c9388422b14`
- cited in: node.lean, receipt dag/derivations/evidence/lean_receipts/campaign_ds-qm204-born-uniqueness-import-boundary_lean_replay.json (BornUniquenessIntegerSlice), record TFQ-1043
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_ds-qm204-born-uniqueness-import-boundary_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_ds-qm204-born-uniqueness-import-boundary_lean_replay.json) (module `BornUniquenessIntegerSlice`): recorded sha256 `b864a81a1b53f2fbd8c94d77ee31217f7b487fec0470f158d1c79c9388422b14` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build BornUniquenessIntegerSlice`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `BornUniquenessIntegerSlice.addSq` | yes | yes | yes | propext | `#print axioms BornUniquenessIntegerSlice.addSq` |
| `BornUniquenessIntegerSlice.cross` | yes | yes | yes | propext | `#print axioms BornUniquenessIntegerSlice.cross` |
| `BornUniquenessIntegerSlice.denom34` | yes | yes | yes | none | `#print axioms BornUniquenessIntegerSlice.denom34` |
| `BornUniquenessIntegerSlice.expandRight` | yes | yes | yes | propext | `#print axioms BornUniquenessIntegerSlice.expandRight` |
| `BornUniquenessIntegerSlice.fourths34` | yes | yes | yes | none | `#print axioms BornUniquenessIntegerSlice.fourths34` |
| `BornUniquenessIntegerSlice.linearSeparates` | yes | yes | yes | none | `#print axioms BornUniquenessIntegerSlice.linearSeparates` |
| `BornUniquenessIntegerSlice.pairNorm` | yes | yes | yes | propext | `#print axioms BornUniquenessIntegerSlice.pairNorm` |
| `BornUniquenessIntegerSlice.quarticSeparates` | yes | yes | yes | none | `#print axioms BornUniquenessIntegerSlice.quarticSeparates` |
| `BornUniquenessIntegerSlice.rot` | yes | yes | yes | Quot.sound, propext | `#print axioms BornUniquenessIntegerSlice.rot` |
| `BornUniquenessIntegerSlice.rotWitness` | yes | yes | yes | none | `#print axioms BornUniquenessIntegerSlice.rotWitness` |
| `BornUniquenessIntegerSlice.sqPair` | yes | yes | yes | propext | `#print axioms BornUniquenessIntegerSlice.sqPair` |
| `BornUniquenessIntegerSlice.squares34` | yes | yes | yes | none | `#print axioms BornUniquenessIntegerSlice.squares34` |
| `BornUniquenessIntegerSlice.subSq` | yes | yes | yes | Quot.sound, propext | `#print axioms BornUniquenessIntegerSlice.subSq` |

- counts toward the grade: yes

### Lean: `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`

- file: [fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean](../../../../../../lean4/DerivationDagQMClosure.lean)
- sha256 (`bytes`): `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154`
- cited in: node.lean, record TFQ-1043
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_structure.json) (module `DerivationDagQMClosure`): recorded sha256 `c9ad9c23a460d7a791d7a22180c2b552f066d11150b391e5241ef20687bd8154` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build DerivationDagQMClosure`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `QuantumMechanics.DerivationDagQMClosure.ds_and_fq_cptp_partial_transpose_born_lp_and_f64_diagnostic_firewall` | yes | yes | yes | none | `#print axioms QuantumMechanics.DerivationDagQMClosure.ds_and_fq_cptp_partial_transpose_born_lp_and_f64_diagnostic_firewall` |

- counts toward the grade: yes

### Lean: `lean4/GleasonTheorem.lean`

- file: [lean4/GleasonTheorem.lean](../../../../../../lean4/GleasonTheorem.lean)
- sha256 (`bytes`): `881e01ee20e9af8f1d0f184edb5062447928fc98916c7a18f546d700fc839343`
- cited in: node.lean, record TFQ-1043
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `GleasonTheorem`): recorded sha256 `881e01ee20e9af8f1d0f184edb5062447928fc98916c7a18f546d700fc839343` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build GleasonTheorem`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `d2_binary_non_bornian_obstruction` | yes | yes | yes | Quot.sound, propext | `#print axioms d2_binary_non_bornian_obstruction` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/12_finite_qm_structure/tfq_1043_ds_qm204_born_uniqueness_import_boundary.md`

- file: [dag/derivations/12_finite_qm_structure/tfq_1043_ds_qm204_born_uniqueness_import_boundary.md](../../../../../../dag/derivations/12_finite_qm_structure/tfq_1043_ds_qm204_born_uniqueness_import_boundary.md)
- sha256 (`lf-normalised`): `b10f6a1e58026069442e581eb0bd1a01985e08bef2819ab19c9ec1ae8bfc5259`
- generated view: listed, not counted
- cited in: record TFQ-1043
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:sha256:00e380c0339e021857f8f47186d2e8bb5c77c3eddbb75d4c0906b21b104a612b#QM206-C5`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche11_admitted_primitives_definitions_and_imported_assumptions_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche5_full_dag_177_node_coverage_witness`
- `external:sha256:de157adb681fa9dd392740354bc72c799b74b3c4493fb38c6da7685aa918b9cd#QM_204-C0`
- `external:sha256:f9b815a51e8e2748a89001239a63f49274febcad5e3e958f9a01c13f0ec6b96a#QM210-C3`

## Routes

Incoming (0):


Outgoing (2):

- `DS-R-BORN-IMPORT` `DERIVED_LEAN`: [DS-QM030-PROJECTION-POSTULATE-AND-BORN-PAIRING-IMPORT](DS-QM030-PROJECTION-POSTULATE-AND-BORN-PAIRING-IMPORT.md) (IMPORTED_ASSUMPTION)
- `DS-R-FIVE-IMPORT` `COMPUTED`: [DS-QM207-211-FIVE-IMPORT-CASCADE](DS-QM207-211-FIVE-IMPORT-CASCADE.md) (COMPUTATIONALLY_CHECKED)

No incoming route.

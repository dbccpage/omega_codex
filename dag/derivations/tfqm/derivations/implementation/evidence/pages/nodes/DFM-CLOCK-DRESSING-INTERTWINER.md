# DFM-CLOCK-DRESSING-INTERTWINER

Stage: [DRESSING_FIELD](../stages/DRESSING_FIELD.md). Status: `PROVED_PROSE`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> If U_S is unitary with U_S^N = I_d, then D^dagger W D = S_C tensor I_d, and D^dagger sends each history state sum_t |t\> tensor U_S^t psi_0 in ker(I - W) to (sum_t |t\>) tensor psi_0.

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 3
- cited Lean, Rust or Python symbols found in their in-repo files: 2
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 1
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: replay a cited Lean declaration and record a receipt whose sha256 matches the current file (see dag/derivations/implementation/evidence/pages/README.md, Verify it yourself)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Exact checks exist only for N = 4, d = 2, U_S = \[\[0,-1\],\[1,0\]\] and psi_0 = (3/5, 4/5); no Lean witness.

## Source status

dag/derivations/24_dressing_field/ravera_dfm_dossier.md record DFM-P3.5-INTERTWINER claims COMPUTATIONALLY_CHECKED; audited status PROVED_PROSE

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs`

- file: [code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs](../../../../../../../../code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs)
- sha256 (`bytes`): `f74b791e64fb93a1810ae81005d8e9dd26b34ba99bee2eb1c4a925b0b0c1bb14`
- cited in: node.source, record TFQ-1116

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `pillar5` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/tests/tfqm/ravera_dfm/dossier.rs`

- file: [code/rust/tests/tfqm/ravera_dfm/dossier.rs](../../../../../../../../code/rust/tests/tfqm/ravera_dfm/dossier.rs)
- sha256 (`bytes`): `166bd33e5e228790c9a5c330973186b71da81ec74a0a7c3f9fa9f298be7ccd34`
- cited in: record TFQ-1116
- check: `cd code/rust && cargo test -p tfqm_ravera_dfm dossier_matches_recorded_evidence`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `dossier_matches_recorded_evidence` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_ravera_dfm dossier_matches_recorded_evidence` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/24_dressing_field/ravera_dfm_dossier.md`

- file: [dag/derivations/24_dressing_field/ravera_dfm_dossier.md](../../../../../../24_dressing_field/ravera_dfm_dossier.md)
- sha256 (`lf-normalised`): `ac8f5800627f3354d9d3c4f3e4f9bcfcb446516459a51f7bbbccba8ad4930496`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/24_dressing_field/tfq_1116_dfm_clock_dressing_intertwiner.md`

- file: [dag/derivations/24_dressing_field/tfq_1116_dfm_clock_dressing_intertwiner.md](../../../../../../dag/derivations/24_dressing_field/tfq_1116_dfm_clock_dressing_intertwiner.md)
- sha256 (`lf-normalised`): `121dc0c411f9fca3ffb68b8a46e813a64d5bc72994f3f8ae428af9f2f0d4d915`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1116
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-DFM-CLOCK-DRESSING-INTERTWINER` `DERIVED_PROSE`: [DFM-PAGE-WOOTTERS-CLOCK-DRESSING](DFM-PAGE-WOOTTERS-CLOCK-DRESSING.md) (DEFINITION)

Outgoing (1):

- `APP-R-DFM-RELATIONAL-TIME-FENCE` `GAP_NO_DERIVATION`: [DFM-RELATIONAL-TIME-FENCE](DFM-RELATIONAL-TIME-FENCE.md) (OPEN)

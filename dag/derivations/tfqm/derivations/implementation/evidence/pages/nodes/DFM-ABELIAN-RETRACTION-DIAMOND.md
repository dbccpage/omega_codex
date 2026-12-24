# DFM-ABELIAN-RETRACTION-DIAMOND

Stage: [DRESSING_FIELD](../stages/DRESSING_FIELD.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> On the diamond graph (4 vertices, 5 edges, b_1 = 2) with the rational connection (3,-5,2,11,-4)/7 and one rational vertex gauge, for each of the 8 spanning trees Pi_T vanishes on the 3 tree edges and Pi_T(A + d_0 lambda) = Pi_T(A).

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

Idempotence and the chord-equals-cycle-holonomy clause are not separately checked; the general statement for all graphs is the (Q,+) specialization of TFQ-0398 and TFQ-0399 and should be cited from there.

## Source status

dag/derivations/24_dressing_field/ravera_dfm_dossier.md record DFM-P3.1-RETRACTION claims COMPUTATIONALLY_CHECKED; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs`

- file: [code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs](../../../../../../../../code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs)
- sha256 (`bytes`): `f74b791e64fb93a1810ae81005d8e9dd26b34ba99bee2eb1c4a925b0b0c1bb14`
- cited in: node.source, record TFQ-1102

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `pillar1` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/tests/tfqm/ravera_dfm/dossier.rs`

- file: [code/rust/tests/tfqm/ravera_dfm/dossier.rs](../../../../../../../../code/rust/tests/tfqm/ravera_dfm/dossier.rs)
- sha256 (`bytes`): `166bd33e5e228790c9a5c330973186b71da81ec74a0a7c3f9fa9f298be7ccd34`
- cited in: record TFQ-1102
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

### Documents and data: `dag/derivations/24_dressing_field/tfq_1102_dfm_abelian_retraction_diamond.md`

- file: [dag/derivations/24_dressing_field/tfq_1102_dfm_abelian_retraction_diamond.md](../../../../../../dag/derivations/24_dressing_field/tfq_1102_dfm_abelian_retraction_diamond.md)
- sha256 (`lf-normalised`): `9ce42220a94c7bdc0534e1453d0c3f96675617db570946bf7b8f071215f72a92`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1102
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-DFM-ABELIAN-RETRACTION-DIAMOND` `COMPUTED`: [DFM-ABELIAN-TREE-PROJECTOR](DFM-ABELIAN-TREE-PROJECTOR.md) (DEFINITION), [DFM-GENERAL-GRAPH-DRESSING](DFM-GENERAL-GRAPH-DRESSING.md) (PROVED_LEAN)

Outgoing (2):

- `APP-R-DFM-DRESSED-CORRELATOR-DIAMOND` `COMPUTED`: [DFM-DRESSED-CORRELATOR-DIAMOND](DFM-DRESSED-CORRELATOR-DIAMOND.md) (COMPUTATIONALLY_CHECKED)
- `APP-R-DFM-TREE-CHANGE-GLZ-SYMANZIK-U` `COMPUTED`: [DFM-TREE-CHANGE-GLZ-SYMANZIK-U](DFM-TREE-CHANGE-GLZ-SYMANZIK-U.md) (COMPUTATIONALLY_CHECKED)

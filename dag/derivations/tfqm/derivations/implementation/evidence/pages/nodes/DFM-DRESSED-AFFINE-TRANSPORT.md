# DFM-DRESSED-AFFINE-TRANSPORT

Stage: [DRESSING_FIELD](../stages/DRESSING_FIELD.md). Status: `PROVED_PROSE`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For invertible rational tetrads and Omega in SO+(1,3; Q), Gamma = e_sigma^{-1} Omega e_sigma' is unchanged under independent frame changes (L_sigma, L_sigma') and satisfies Gamma^T g_sigma Gamma = g_sigma'.

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 3
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 2
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: replay a cited Lean declaration and record a receipt whose sha256 matches the current file (see dag/derivations/implementation/evidence/pages/README.md, Verify it yourself)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Exact 4x4 checks exist for two fixed tetrads, one boost-rotation frame change and Omega = Lambda(1/2), with the group law at beta = 1/3, 1/2; no Lean witness in dimension 4.

## Source status

dag/derivations/24_dressing_field/ravera_dfm_dossier.md record DFM-P3.9-TRANSPORT claims PROVED_LEAN; audited status PROVED_PROSE

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/src/qm/campaigns/ravera_dfm.rs`

- file: [code/rust/src/qm/campaigns/ravera_dfm.rs](../../../../../../code/rust/src/qm/campaigns/ravera_dfm.rs)
- sha256 (`bytes`): `4b865159ebe5a6ab9cd60382784354719fe46dc71f3346e817fdaae8162f646f`
- cited in: node.rust, record TFQ-1135
- check: `cd code/rust && cargo test -p theory_of_finite_qm test_cartan_regge_lorentz_tetrad_dfm_control`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `test_cartan_regge_lorentz_tetrad_dfm_control` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p theory_of_finite_qm test_cartan_regge_lorentz_tetrad_dfm_control` |

- counts toward the grade: yes

### Rust: `code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs`

- file: [code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs](../../../../../../../../code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs)
- sha256 (`bytes`): `f74b791e64fb93a1810ae81005d8e9dd26b34ba99bee2eb1c4a925b0b0c1bb14`
- cited in: node.source, record TFQ-1135

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `pillar9` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/tests/tfqm/ravera_dfm/dossier.rs`

- file: [code/rust/tests/tfqm/ravera_dfm/dossier.rs](../../../../../../../../code/rust/tests/tfqm/ravera_dfm/dossier.rs)
- sha256 (`bytes`): `166bd33e5e228790c9a5c330973186b71da81ec74a0a7c3f9fa9f298be7ccd34`
- cited in: record TFQ-1135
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

### Documents and data: `dag/derivations/24_dressing_field/tfq_1135_dfm_dressed_affine_transport.md`

- file: [dag/derivations/24_dressing_field/tfq_1135_dfm_dressed_affine_transport.md](../../../../../../dag/derivations/24_dressing_field/tfq_1135_dfm_dressed_affine_transport.md)
- sha256 (`lf-normalised`): `5b0829d6a2c49e9dd36b0517c7287b98681e85bd05b64ff4a969f57e44ee8df6`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1135
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-DFM-DRESSED-AFFINE-TRANSPORT` `DERIVED_PROSE`: [DFM-CARTAN-REGGE-TETRAD](DFM-CARTAN-REGGE-TETRAD.md) (DEFINITION), [DFM-BOOST-PLANE-LEAN](DFM-BOOST-PLANE-LEAN.md) (PROVED_LEAN)

Outgoing (1):

- `APP-R-DFM-HINGE-HOLONOMY-WITNESS` `COMPUTED`: [DFM-HINGE-HOLONOMY-WITNESS](DFM-HINGE-HOLONOMY-WITNESS.md) (COMPUTATIONALLY_CHECKED)

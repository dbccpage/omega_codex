# DFM-BPHZ-SECTOR-KERNEL

Stage: [DRESSING_FIELD](../stages/DRESSING_FIELD.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For K(z; lambda) = (1 + z lambda) / (lambda (1 + lambda)) at z = 3/5, the four-term sum K1(z)K2(z) - K1(z)K2(0) - K1(0)K2(z) + K1(0)K2(0) equals (z/(1+lambda_1))(z/(1+lambda_2)) at 9 rational (lambda_1, lambda_2) pairs, with formal value z^2 = 9/25 at (0, 0).

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
- cited Lean, Rust or Python symbols found in their in-repo files: 1
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: replay a cited Lean declaration and record a receipt whose sha256 matches the current file (see dag/derivations/implementation/evidence/pages/README.md, Verify it yourself)

## Flags

- `computational_no_runnable_test`: 2 in-repo Rust or Python symbol(s) cited, none a test. COMPUTATIONALLY_CHECKED with no in-repo runnable Rust or Python test cited.

## Imported structure

None recorded.

## Bottleneck

The identity is distributivity on one declared toy kernel; it is not Zimmermann's forest formula on a Feynman integrand and fixes no renormalization scheme.

## Source status

dag/derivations/24_dressing_field/ravera_dfm_dossier.md record DFM-P3.3-BPHZ claims COMPUTATIONALLY_CHECKED; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs`

- file: [code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs](../../../../../../../../code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs)
- sha256 (`bytes`): `f74b791e64fb93a1810ae81005d8e9dd26b34ba99bee2eb1c4a925b0b0c1bb14`
- cited in: node.source, record TFQ-1109

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `pillar3` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `dag/derivations/24_dressing_field/ravera_dfm_dossier.md`

- file: [dag/derivations/24_dressing_field/ravera_dfm_dossier.md](../../../../../../24_dressing_field/ravera_dfm_dossier.md)
- sha256 (`lf-normalised`): `ac8f5800627f3354d9d3c4f3e4f9bcfcb446516459a51f7bbbccba8ad4930496`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/24_dressing_field/tfq_1109_dfm_bphz_sector_kernel.md`

- file: [dag/derivations/24_dressing_field/tfq_1109_dfm_bphz_sector_kernel.md](../../../../../../dag/derivations/24_dressing_field/tfq_1109_dfm_bphz_sector_kernel.md)
- sha256 (`lf-normalised`): `9994495f3b0a6caf7469eb77ede63bb40e36b4be8b374c6fb4f5b834dd879355`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1109
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-DFM-BPHZ-SECTOR-KERNEL` `COMPUTED`: [DFM-TREE-MOMENTUM-ROUTING](DFM-TREE-MOMENTUM-ROUTING.md) (DEFINITION)

Outgoing (1):

- `APP-R-DFM-BPHZ-CONTINUUM-FENCE` `GAP_NO_DERIVATION`: [DFM-BPHZ-CONTINUUM-FENCE](DFM-BPHZ-CONTINUUM-FENCE.md) (OPEN)

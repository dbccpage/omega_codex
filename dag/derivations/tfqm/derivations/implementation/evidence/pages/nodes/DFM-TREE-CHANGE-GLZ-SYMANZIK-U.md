# DFM-TREE-CHANGE-GLZ-SYMANZIK-U

Stage: [DRESSING_FIELD](../stages/DRESSING_FIELD.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> On the diamond graph, the 2x2 chord-coordinate matrix from a fixed tree T_0 to each of the 8 trees has determinant +1 or -1, and det(C_T diag(alpha) C_T^T) = U_G(alpha) = 247 for every tree at alpha = (2,3,5,7,11), with U_G(1,...,1) = 8.

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
- cited Lean, Rust or Python symbols found in their in-repo files: 2
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: replay a cited Lean declaration and record a receipt whose sha256 matches the current file (see dag/derivations/implementation/evidence/pages/README.md, Verify it yourself)

## Flags

- `computational_no_runnable_test`: 3 in-repo Rust or Python symbol(s) cited, none a test. COMPUTATIONALLY_CHECKED with no in-repo runnable Rust or Python test cited.

## Imported structure

- Kirchhoff matrix-tree theorem for the general graph statement

## Bottleneck

The general claims (tree change acts by GL(b_1, Z); det L_T(alpha) = U_G(alpha) for every graph and positive alpha) are the classical matrix-tree theorem and are cited, not proved here.

## Source status

dag/derivations/24_dressing_field/ravera_dfm_dossier.md record DFM-P3.1-SYMANZIK claims COMPUTATIONALLY_CHECKED; audited status COMPUTATIONALLY_CHECKED

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs`

- file: [code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs](../../../../../../../../code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs)
- sha256 (`bytes`): `f74b791e64fb93a1810ae81005d8e9dd26b34ba99bee2eb1c4a925b0b0c1bb14`
- cited in: node.source, record TFQ-1103

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `pillar1` (rust_symbol) | yes | yes | yes | - | - |
| `pillar3` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Documents and data: `dag/derivations/24_dressing_field/ravera_dfm_dossier.md`

- file: [dag/derivations/24_dressing_field/ravera_dfm_dossier.md](../../../../../../24_dressing_field/ravera_dfm_dossier.md)
- sha256 (`lf-normalised`): `ac8f5800627f3354d9d3c4f3e4f9bcfcb446516459a51f7bbbccba8ad4930496`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/24_dressing_field/tfq_1103_dfm_tree_change_glz_symanzik_u.md`

- file: [dag/derivations/24_dressing_field/tfq_1103_dfm_tree_change_glz_symanzik_u.md](../../../../../../dag/derivations/24_dressing_field/tfq_1103_dfm_tree_change_glz_symanzik_u.md)
- sha256 (`lf-normalised`): `4cc1777692d5ed55d059548d259f8be2412d34486357234a4e85f566391453ca`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1103
- counts toward the grade: no

## Routes

Incoming (1):

- `APP-R-DFM-TREE-CHANGE-GLZ-SYMANZIK-U` `COMPUTED`: [DFM-ABELIAN-RETRACTION-DIAMOND](DFM-ABELIAN-RETRACTION-DIAMOND.md) (COMPUTATIONALLY_CHECKED), [DFM-TREE-CHANGE](DFM-TREE-CHANGE.md) (PROVED_LEAN)

Outgoing (2):

- `APP-R-DFM-SYMANZIK-QED-AE-FENCE` `GAP_NO_DERIVATION`: [DFM-SYMANZIK-QED-AE-FENCE](DFM-SYMANZIK-QED-AE-FENCE.md) (OPEN)
- `APP-R-DFM-TWO-FOREST-F0-DIAMOND` `COMPUTED`: [DFM-TWO-FOREST-F0-DIAMOND](DFM-TWO-FOREST-F0-DIAMOND.md) (COMPUTATIONALLY_CHECKED)

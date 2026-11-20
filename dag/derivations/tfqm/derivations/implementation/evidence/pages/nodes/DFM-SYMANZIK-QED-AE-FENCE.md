# DFM-SYMANZIK-QED-AE-FENCE

Stage: [DRESSING_FIELD](../stages/DRESSING_FIELD.md). Status: `OPEN`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The dossier claim that rational intervals built from U_G bracket the imported 1-to-4-loop QED series a_e to 12 decimal places has no check in the cited replay module.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 6
- distinct cited Lean declarations covered by a current replay receipt: 3
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (1 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

- 1-to-4-loop QED coefficients of a_e
- fine-structure constant value

## Bottleneck

The edges and the weights are supplied. These eight subsets are one graph, not a theorem for every graph. The QED loop coefficients, the fine-structure constant, and continuum Feynman-parameter integrals stay open.

## Source status

dag/derivations/24_dressing_field/ravera_dfm_dossier.md record DFM-P3.1-FENCE claims COMPUTATIONALLY_CHECKED; audited status OPEN

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `lean4/DressingFieldSymanzikQedAeFence.lean`

- file: [lean4/DressingFieldSymanzikQedAeFence.lean](../../../../../../lean4/DressingFieldSymanzikQedAeFence.lean)
- sha256 (`bytes`): `dc8005487bfbfa82b21ba0f01478fdff811ee8b8ccf418763fc6b57ec9c2d516`
- cited in: node.lean, node.source, receipt dag/derivations/evidence/lean_receipts/campaign_dfm-symanzik-qed-ae-fence_lean_replay.json (DressingFieldSymanzikQedAeFence), record TFQ-1104
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/campaign_dfm-symanzik-qed-ae-fence_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/campaign_dfm-symanzik-qed-ae-fence_lean_replay.json) (module `DressingFieldSymanzikQedAeFence`): recorded sha256 `dc8005487bfbfa82b21ba0f01478fdff811ee8b8ccf418763fc6b57ec9c2d516` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: propext; only standard axioms: yes
- check: `cd lean4 && lake build DressingFieldSymanzikQedAeFence`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `DressingFieldSymanzikQedAeFence.component_counts` | yes | yes | yes | propext | `#print axioms DressingFieldSymanzikQedAeFence.component_counts` |
| `DressingFieldSymanzikQedAeFence.cotree_sums` | yes | yes | yes | propext | `#print axioms DressingFieldSymanzikQedAeFence.cotree_sums` |
| `DressingFieldSymanzikQedAeFence.three_bit_masks_are_listed` | yes | yes | yes | propext | `#print axioms DressingFieldSymanzikQedAeFence.three_bit_masks_are_listed` |
| `component_counts` | yes | yes | yes | propext | `#print axioms component_counts` |
| `cotree_sums` | yes | yes | yes | propext | `#print axioms cotree_sums` |
| `three_bit_masks_are_listed` | yes | yes | yes | propext | `#print axioms three_bit_masks_are_listed` |

- counts toward the grade: yes

### Python: `dag/derivations/24_dressing_field/checks/dfm-symanzik-qed-ae-fence.py`

- file: [dag/derivations/24_dressing_field/checks/dfm-symanzik-qed-ae-fence.py](../../../../../../dag/derivations/24_dressing_field/checks/dfm-symanzik-qed-ae-fence.py)
- sha256 (`bytes`): `be5d60d7c636f098788bce380bfa3771741e2232e2e3793e17fe82981066fa7b`
- cited in: node.source, record TFQ-1104
- counts toward the grade: yes

### Documents and data: `dag/derivations/24_dressing_field/ravera_dfm_dossier.md`

- file: [dag/derivations/24_dressing_field/ravera_dfm_dossier.md](../../../../../../dag/derivations/24_dressing_field/ravera_dfm_dossier.md)
- sha256 (`lf-normalised`): `ac8f5800627f3354d9d3c4f3e4f9bcfcb446516459a51f7bbbccba8ad4930496`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/24_dressing_field/tfq_1104_dfm_symanzik_qed_ae_fence.md`

- file: [dag/derivations/24_dressing_field/tfq_1104_dfm_symanzik_qed_ae_fence.md](../../../../../../dag/derivations/24_dressing_field/tfq_1104_dfm_symanzik_qed_ae_fence.md)
- sha256 (`lf-normalised`): `57228981637eac5c57b49ab47a1e8f6f7f3b0823c2b0402882126efae2eb849a`
- generated view: listed, not counted
- cited in: node.source, record TFQ-1104
- counts toward the grade: no

### Documents and data: `dag/derivations/independent/dfm-symanzik-qed-ae-fence.md`

- file: [dag/derivations/independent/dfm-symanzik-qed-ae-fence.md](../../../../../../dag/derivations/independent/dfm-symanzik-qed-ae-fence.md)
- sha256 (`lf-normalised`): `81875fb7e53ea099f1baf726cb475ff734eced9bf6e2ecc78c9d3c52341be5bc`
- cited in: node.source
- counts toward the grade: yes

## Routes

Incoming (1):

- `APP-R-DFM-SYMANZIK-QED-AE-FENCE` `GAP_NO_DERIVATION`: [DFM-TREE-CHANGE-GLZ-SYMANZIK-U](DFM-TREE-CHANGE-GLZ-SYMANZIK-U.md) (COMPUTATIONALLY_CHECKED), [DFM-CONTINUUM-INTERFACE](DFM-CONTINUUM-INTERFACE.md) (OPEN)

Outgoing (0):


# CAW-QUATERNION-ACTION-CHAIN-RULE

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `REFUTED`. Evidence grade: **E1**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The source states that eq. (3.2) holds for quaternion actions. For the pure quaternion path A(s) = (pi/2)(cos s i + sin s j), exp(A(s)) = cos s i + sin s j, whose derivative -sin s i + cos s j differs from A'(s) exp(A(s)) = -(pi/2) k and from exp(A(s)) A'(s) = (pi/2) k. The exponential chain rule used in the proof holds only when the action commutes with its derivatives, for example a fixed rotation direction, which is the case used in Section 4(b).

## Grade

Evidence grade **E1** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 1
- cited Lean, Rust or Python symbols found in their in-repo files: 0
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 1
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: cite a Lean, Rust or Python symbol that exists in an in-repo file

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Witness in SymPy only; the Pauli and Dirac derivations with fixed direction are not checked here (see CAW-RELATIVISTIC-EXTENSIONS).

## Source status

Exact SymPy: quaternion_exp_closed_form and quaternion_chain_rule_fails.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Python: `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

- file: [dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py](../../../../../../dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py)
- sha256 (`bytes`): `1a0c9b4351707966f8f73fc30378e6a5f84657af7b40d65ba1738dd4c4ccf63c`
- cited in: node.source, record TFQ-2629
- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md`

- file: [dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md)
- sha256 (`lf-normalised`): `a33c52be05163ae136accb2ec1e1ca27c585806683b3ab7b2e8802a53b1ebee5`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2629_caw_quaternion_action_chain_rule.md`

- file: [dag/derivations/20_continuum_interface/tfq_2629_caw_quaternion_action_chain_rule.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2629_caw_quaternion_action_chain_rule.md)
- sha256 (`lf-normalised`): `73c2b7c86c32e9527a94d739e19da9c81ac092484f3cb630b6c8d85c8419d63a`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2629
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:doi:10.1098/rspa.2025.0413`

## Routes

Incoming (1):

- `CAW-R-QUATERNION-ACTION-CHAIN-RULE` `COMPUTED`: [CAW-SCHRODINGER-RESIDUAL-IDENTITY](CAW-SCHRODINGER-RESIDUAL-IDENTITY.md) (PROVED_LEAN)

Outgoing (0):


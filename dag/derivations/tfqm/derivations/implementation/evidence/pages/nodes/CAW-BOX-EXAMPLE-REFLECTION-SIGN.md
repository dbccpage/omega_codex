# CAW-BOX-EXAMPLE-REFLECTION-SIGN

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `REFUTED`. Evidence grade: **E1**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> In Example 3.7 the four reflection branches (x - x0, x + x0, 2L - (x + x0), 2L - (x - x0)) carry the same constant amplitude sqrt(2/L)/(2i), and the sum is printed as sqrt(2/L) sum_k exp(-i E_k t/hbar) sin(pi k x0/L) sin(pi k x/L). With pL/hbar = pi k, equal amplitudes give 4 cos(pi k x/L) cos(pi k x0/L) instead, which does not vanish at the walls; the printed sin * sin needs a factor -1 per wall reflection, a boundary condition the source does not state.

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

Each branch wave is exact (constant amplitude); the failure is in the branch weights of the sum, which the construction does not supply.

## Source status

Exact SymPy: box_equal_amplitudes_give_cos_cos and box_reflection_sign_gives_sin_sin; read against Example 3.7, p. 11.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Python: `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

- file: [dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py](../../../../../../dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py)
- sha256 (`bytes`): `1a0c9b4351707966f8f73fc30378e6a5f84657af7b40d65ba1738dd4c4ccf63c`
- cited in: node.source, record TFQ-2635
- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md`

- file: [dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md)
- sha256 (`lf-normalised`): `a33c52be05163ae136accb2ec1e1ca27c585806683b3ab7b2e8802a53b1ebee5`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2635_caw_box_example_reflection_sign.md`

- file: [dag/derivations/20_continuum_interface/tfq_2635_caw_box_example_reflection_sign.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2635_caw_box_example_reflection_sign.md)
- sha256 (`lf-normalised`): `fa24242f1e980efd329aa58f3c648687f0d078a033934f3258bfbb04443a3721`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2635
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:doi:10.1098/rspa.2025.0413`

## Routes

Incoming (1):

- `CAW-R-BOX-EXAMPLE-REFLECTION-SIGN` `COMPUTED`: [CAW-PAPER-EXAMPLES-HARMONIC-CLASS](CAW-PAPER-EXAMPLES-HARMONIC-CLASS.md) (COMPUTATIONALLY_CHECKED)

Outgoing (0):


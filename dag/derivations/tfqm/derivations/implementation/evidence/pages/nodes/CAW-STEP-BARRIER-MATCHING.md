# CAW-STEP-BARRIER-MATCHING

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `REFUTED`. Evidence grade: **E1**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> For the step potential of Example 3.8 with 0 \< pT \< p0, the printed conditions (p0/M) rho0 = (p0/M) rhoT + (pT/M) rhoR and (rhoT + 2 rhoR)(p0/M)^2 = (rho0 + rhoR)(p0/M)^2 = ((p0/M)^2 + (pT/M)^2) rhoT have no solution with rho0 \> 0, also after replacing the first by the flux balance p0 rho0 = pT rhoT + p0 rhoR; the textbook densities ((p0-pT)/(p0+pT))^2 rho0 and (2 p0/(p0+pT))^2 rho0 violate them; below the barrier no real nonnegative amplitudes satisfy continuity of psi and psi prime. The final wave of Example 3.8 is the textbook one, quoted rather than derived.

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

Refutes the derivation of the coefficients in the example, not the textbook wave.

## Source status

Exact SymPy: step_printed_system_has_no_solution, step_corrected_flux_still_no_solution, step_textbook_coefficients, step_evanescent_real_amplitudes_fail.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Python: `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

- file: [dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py](../../../../../../dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py)
- sha256 (`bytes`): `1a0c9b4351707966f8f73fc30378e6a5f84657af7b40d65ba1738dd4c4ccf63c`
- cited in: node.source, record TFQ-2628
- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md`

- file: [dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md)
- sha256 (`lf-normalised`): `a33c52be05163ae136accb2ec1e1ca27c585806683b3ab7b2e8802a53b1ebee5`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2628_caw_step_barrier_matching.md`

- file: [dag/derivations/20_continuum_interface/tfq_2628_caw_step_barrier_matching.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2628_caw_step_barrier_matching.md)
- sha256 (`lf-normalised`): `2139549a576b78b871faae43dfec00715ceee86b2c84824dca8d0584d2e7ec24`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2628
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:doi:10.1098/rspa.2025.0413`

## Routes

Incoming (1):

- `CAW-R-STEP-BARRIER-MATCHING` `COMPUTED`: [CAW-LOHMILLER-SLOTINE-2026-SOURCE](CAW-LOHMILLER-SLOTINE-2026-SOURCE.md) (SOURCE_RECORD)

Outgoing (0):


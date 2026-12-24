# CAW-BELL-SPINOR-DETECTOR

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `REFUTED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The source states that the classical correlation of two spinning particles is exactly -n1.n2 when Bell's binary detectors are replaced by a classical spinor detector pair. Any model whose two local readouts are numbers in \[-1, 1\] determined by the local setting and a shared variable with a nonnegative distribution has |CHSH| \<= 2, while -n1.n2 reaches 2 sqrt 2 at the standard settings. The detector of eq. (4.31) returns a spinor, not a number, and the source's correlation (4.27) is the inner product of the two readouts, which is not an average of products of local outcomes; so it does not give a local model of the +-1 records the experiments report.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 1
- cited Lean, Rust or Python symbols found in their in-repo files: 3
- distinct cited Lean declarations covered by a current replay receipt: 3
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (0 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

The bound and the 2 sqrt 2 witness are proved in Lean (existing module); the reading of eqs. (4.26)-(4.31) as a vector-valued readout is prose.

## Source status

Existing kernel-checked theorems in CHSHNormAdmission.lean (deterministic_local_bound, positive_mixture_bound, l2_attainment); read against eqs. (4.26)-(4.31) on 2026-11-11.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Sciences/Physics/Quantum/CHSHNormAdmission.lean`

- file: [fm/lean/Sciences/Physics/Quantum/CHSHNormAdmission.lean](../../../../../../lean4/CHSHNormAdmission.lean)
- sha256 (`bytes`): `d6cad9923f21d57a20dd0ef7216df1c4199e255e52ae50997e8a4953974b1700`
- cited in: node.lean, record TFQ-2632
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json](../../../../../../evidence/lean_receipts/lean_replay_campaign_finite_qm_core.json) (module `CHSHNormAdmission`): recorded sha256 `d6cad9923f21d57a20dd0ef7216df1c4199e255e52ae50997e8a4953974b1700` matches the current file; exit code 0; Lean 4.35.0; Mathlib `56a005855ea1`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build CHSHNormAdmission`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `CHSHNormAdmission.deterministic_local_bound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.deterministic_local_bound` |
| `CHSHNormAdmission.l2_attainment` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.l2_attainment` |
| `CHSHNormAdmission.positive_mixture_bound` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms CHSHNormAdmission.positive_mixture_bound` |

- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md`

- file: [dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md)
- sha256 (`lf-normalised`): `a33c52be05163ae136accb2ec1e1ca27c585806683b3ab7b2e8802a53b1ebee5`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2632_caw_bell_spinor_detector.md`

- file: [dag/derivations/20_continuum_interface/tfq_2632_caw_bell_spinor_detector.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2632_caw_bell_spinor_detector.md)
- sha256 (`lf-normalised`): `e3f2eeabf8f850ed1383eb84de42c28cfd17b6d088d77b5bd600ea31efb6e81b`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2632
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:doi:10.1098/rspa.2025.0413`

## Routes

Incoming (1):

- `CAW-R-BELL-SPINOR-DETECTOR` `DERIVED_LEAN`: [FQ-CHSH-NORM-ADMISSION-COMPARISON](FQ-CHSH-NORM-ADMISSION-COMPARISON.md) (PROVED_LEAN)

Outgoing (0):


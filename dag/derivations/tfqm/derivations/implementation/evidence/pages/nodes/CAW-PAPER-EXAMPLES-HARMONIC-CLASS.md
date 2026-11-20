# CAW-PAPER-EXAMPLES-HARMONIC-CLASS

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E1**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The checked local branches have harmonic amplitude and zero Schrodinger residual: a=t^(-1/2), phi=m x^2/(2t), V=0 in one dimension for t\>0; the stationary outgoing three-dimensional radial branch a=1/r, phi=p r-p^2 t/(2m), V=0 for r\>0; constant-amplitude free phases; a=(sin omega t)^(-1/2), phi=m omega x^2 cot(omega t)/2, V=m omega^2 x^2/2 for 0\<omega t\<pi; and the free two-dimensional initial-position kernel a=1/t, phi=m r^2/(2t), V=0 for t\>0. Overall constant factors are omitted and m,hbar,omega are positive. The 1/r branch is not the time-dependent free kernel in three dimensions. The stationary outgoing two-dimensional radial choice a=r^(-1/2), phi=p r-p^2 t/(2m), V=0 satisfies both classical equations but has nonzero Schrodinger residual for r\>0.

## Grade

Evidence grade **E1** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 2
- cited Lean, Rust or Python symbols found in their in-repo files: 0
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 2
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: cite a Lean, Rust or Python symbol that exists in an in-repo file

## Flags

- `computational_no_runnable_test`: 2 in-repo Rust or Python symbol(s) cited, none a test. COMPUTATIONALLY_CHECKED with no in-repo runnable Rust or Python test cited.

## Imported structure

None recorded.

## Bottleneck

These are checks of the listed local branches, not their normalisation, delta initial limits, wall conditions, composition or unitarity. Exact local branches are not limited to quadratic potentials: a=1, phi=lambda(x^3-3xy^2), V=-9 lambda^2(x^2+y^2)^2/(2m) is an exact branch in a quartic potential (cubic_potential_exact_branch_2d). It does not establish an exact classical propagator for that potential.

## Source status

Exact SymPy: point_source_1d, point_hole_3d, constant_amplitude_1d, oscillator_point_source_1d and free_kernel_2d pass all three equations; stationary_outgoing_radial_2d fails Schrodinger with residual (hbar^2/8m) r^(-5/2) times the phase. Revised 2026-11-11: the radial fixture was previously mislabelled a two-dimensional point source.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Python: `dag/derivations/20_continuum_interface/checks/caw-paper-examples-harmonic-class.py`

- file: [dag/derivations/20_continuum_interface/checks/caw-paper-examples-harmonic-class.py](../../../../../../dag/derivations/20_continuum_interface/checks/caw-paper-examples-harmonic-class.py)
- sha256 (`bytes`): `046ee4c0bb6d2b95bae55cfefef904ad03e90548cabdb8eaf6da87ff39ea38c5`
- cited in: node.source, record TFQ-2627
- counts toward the grade: yes

### Python: `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

- file: [dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py](../../../../../../dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py)
- sha256 (`bytes`): `1a0c9b4351707966f8f73fc30378e6a5f84657af7b40d65ba1738dd4c4ccf63c`
- cited in: node.source, record TFQ-2627
- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md`

- file: [dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md)
- sha256 (`lf-normalised`): `a33c52be05163ae136accb2ec1e1ca27c585806683b3ab7b2e8802a53b1ebee5`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2627_caw_paper_examples_harmonic_class.md`

- file: [dag/derivations/20_continuum_interface/tfq_2627_caw_paper_examples_harmonic_class.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2627_caw_paper_examples_harmonic_class.md)
- sha256 (`lf-normalised`): `c0db128b5981d953f7a078f464511e325e5b70dba5183754cb632881d687e378`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2627
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:doi:10.1098/rspa.2025.0413`

## Routes

Incoming (1):

- `CAW-R-PAPER-EXAMPLES-HARMONIC-CLASS` `COMPUTED`: [CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE](CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE.md) (PROVED_LEAN)

Outgoing (2):

- `CAW-R-BOX-EXAMPLE-REFLECTION-SIGN` `COMPUTED`: [CAW-BOX-EXAMPLE-REFLECTION-SIGN](CAW-BOX-EXAMPLE-REFLECTION-SIGN.md) (REFUTED)
- `CAW-R-KERNEL-PROPAGATOR-EQUIVALENCE` `GAP_NO_DERIVATION`: [CAW-KERNEL-PROPAGATOR-EQUIVALENCE](CAW-KERNEL-PROPAGATOR-EQUIVALENCE.md) (OPEN)

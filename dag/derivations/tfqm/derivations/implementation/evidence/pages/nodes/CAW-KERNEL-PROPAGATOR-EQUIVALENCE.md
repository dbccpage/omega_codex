# CAW-KERNEL-PROPAGATOR-EQUIVALENCE

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `OPEN`. Evidence grade: **E0**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> When is a kernel K(x,t;y,0) built from classical action and density the Schrodinger propagator, and not only a local solution? The obligations are: (i) (i hbar d/dt - H_x) K = 0 for t \> 0; (ii) K(x,t;y,0) -\> delta(x - y) as t -\> 0+ in the distributional sense, with the normalization constant fixed; (iii) the composition law K(t+s) = K(t) K(s) as operators, the integral over the intermediate point included; (iv) unitarity of the evolution and the boundary conditions. Local exactness, (i) alone, is what CAW-PAPER-EXAMPLES-HARMONIC-CLASS checks for the free kernels in one, two and three dimensions and the oscillator kernel; it does not give (ii)-(iv), and a kernel can solve the equation locally without the delta initial condition or the composition law. First target: the free propagator, where normalization, composition and the distributional limit can be established independently of the classical construction. Second target: a nonquadratic potential, with no time-rescaling assumption imported.

## Grade

Evidence grade **E0** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 0
- cited Lean, Rust or Python symbols found in their in-repo files: 0
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 0
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: cite at least one in-repo file that bears on the statement

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Needs distributions (the delta limit), oscillatory Gaussian integrals for the composition law, and unitarity on L^2; none is formalized here. The classical construction in the source is local; the propagator obligations are global.

## Source status

Stated 2026-11-11 from the review of the exchange; no check of (ii)-(iv) has been run.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md`

- file: [dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md)
- sha256 (`lf-normalised`): `a33c52be05163ae136accb2ec1e1ca27c585806683b3ab7b2e8802a53b1ebee5`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2638_caw_kernel_propagator_equivalence.md`

- file: [dag/derivations/20_continuum_interface/tfq_2638_caw_kernel_propagator_equivalence.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2638_caw_kernel_propagator_equivalence.md)
- sha256 (`lf-normalised`): `fc46d33cf0ef83c7c86efd0bcf4900d2c041fe2dd01d064510e9e927725eb0d2`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2638
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:2605.20443`
- `external:doi:10.1098/rspa.2025.0413`

## Routes

Incoming (1):

- `CAW-R-KERNEL-PROPAGATOR-EQUIVALENCE` `GAP_NO_DERIVATION`: [CAW-KERNEL-RESTRICTED-CLAIM](CAW-KERNEL-RESTRICTED-CLAIM.md) (OPEN), [CAW-PAPER-EXAMPLES-HARMONIC-CLASS](CAW-PAPER-EXAMPLES-HARMONIC-CLASS.md) (COMPUTATIONALLY_CHECKED)

Outgoing (0):


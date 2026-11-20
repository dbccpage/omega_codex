# CAW-KERNEL-RESTRICTED-CLAIM

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `OPEN`. Evidence grade: **E1**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The September 2026 reply (arXiv:2605.20443v5) distinguishes classical distributional kernel branches from general waves formed by integration against initial data, and explicitly assumes harmonic amplitude for the former. For a branch satisfying the classical Hamilton-Jacobi and continuity equations in the original variables, CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE gives local exactness if and only if its amplitude is harmonic. A finite sum is exact if and only if its residuals sum to zero. For an amplitude R(T(x,t)), Lap R(T) = R''(T)|grad T|^2 + R'(T)Lap T; this need not vanish, but grad T != 0 alone does not imply a nonzero result. The authors instead describe the Duru-Kleinert step as a fixed-energy equivalence of stationary operators. That equivalence must be checked as stated, with measure and domain hypotheses. It does not supply the classical Hamilton-Jacobi equation for the polar phase of a final eigenfunction: the exact oscillator ground state has nonharmonic amplitude and H+Q=0 with H and Q nonzero. Consequently harmonicity is not required of a general mapped eigenwave. Open: the class of potentials with exact classical kernels, the fixed-energy operator equivalence used by the construction, and the propagator obligations of CAW-KERNEL-PROPAGATOR-EQUIVALENCE. Theorem 3.2 is not refuted by the single-branch Gaussian.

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

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

Not assessed as a general theorem: needs the stated Duru-Kleinert operator identity for the proposed nonquadratic case, its measure and domain hypotheses, justified continuous superposition, and distributional initial conditions. The later nonlinear-potential follow-up is outside this review.

## Source status

Read from arXiv:2605.20443v5, including the fixed-energy distinction. Exact symbolic checks cover the composed-time chain rule, the listed local kernels, and the oscillator ground-state counterexample to an unconditional eigenwave harmonicity requirement. The latter is in dag/derivations/evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py. No proof of the complete stationary mapping or general propagator is supplied.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Python: `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

- file: [dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py](../../../../../../dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py)
- sha256 (`bytes`): `1a0c9b4351707966f8f73fc30378e6a5f84657af7b40d65ba1738dd4c4ccf63c`
- cited in: node.source, record TFQ-2637
- counts toward the grade: yes

### Python: `dag/derivations/evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py`

- file: [dag/derivations/evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py](../../../../../../dag/derivations/evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py)
- sha256 (`bytes`): `a8ba37f42fa47f369a9acb296e270f0184528f7e5f10756f26bf0a845edb6c0e`
- cited in: node.source, record TFQ-2637
- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md`

- file: [dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md)
- sha256 (`lf-normalised`): `a33c52be05163ae136accb2ec1e1ca27c585806683b3ab7b2e8802a53b1ebee5`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2637_caw_kernel_restricted_claim.md`

- file: [dag/derivations/20_continuum_interface/tfq_2637_caw_kernel_restricted_claim.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2637_caw_kernel_restricted_claim.md)
- sha256 (`lf-normalised`): `611e7abd7307db4247da8e64424d4c9c1937cdbc226c372674f390eb2c6a6f5f`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2637
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:2605.20443`
- `external:arxiv:2606.05197`
- `external:doi:10.1098/rspa.2025.0413`

## Routes

Incoming (1):

- `CAW-R-KERNEL-RESTRICTED-CLAIM` `GAP_NO_DERIVATION`: [CAW-SOURCE-EXCHANGE-2026](CAW-SOURCE-EXCHANGE-2026.md) (SOURCE_RECORD), [CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE](CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE.md) (PROVED_LEAN)

Outgoing (1):

- `CAW-R-KERNEL-PROPAGATOR-EQUIVALENCE` `GAP_NO_DERIVATION`: [CAW-KERNEL-PROPAGATOR-EQUIVALENCE](CAW-KERNEL-PROPAGATOR-EQUIVALENCE.md) (OPEN)

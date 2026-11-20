# CAW-SOURCE-EXCHANGE-2026

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `SOURCE_RECORD`. Evidence grade: **E1**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> The published exchange on the source, recorded separately and by version; neither side's assertions are adopted. (1) G. Vattay, "Comment on 'On computing quantum waves exactly from classical action'", arXiv:2605.02621 v1 (2026-05-04): the derivation neglects the spatial derivatives of the amplitude and so omits the quantum potential; the equivalence is the standard semiclassical approximation; the examples either have vanishing quantum potential by their geometry or import quantum eigenfunctions through the initial conditions. (2) W. Lohmiller and J.-J. Slotine, "Interpreting Bohm-like quantum potentials in 'Computing quantum waves exactly from classical action'", arXiv:2605.20443 (v1 2026-05-19; v5 2026-09-20): the vanishing Bohm-like term is claimed for the density propagated by a point-source kernel, not for the superposed wave, which has nonzero quantum potential; harmonicity of the propagated square-root density is stated as an assumption; a time rescaling may be required to obtain it, computed in closed form for the hydrogen atom. (3) G. Vattay, reply to (2), arXiv:2606.05197 v1 (2026-05-22): the rescaling of (2) uses a position-dependent time t'(x,t) with sqrt(rho) = R(t'(x,t)); by the multivariable chain rule Lap R(t') = R''(t') |grad t'|^2 + R'(t') Lap t' (its eq. 2), which need not vanish for position-dependent t'; this is a generic possibility, not a consequence of grad t' != 0 alone; the framework is the Van Vleck propagator, which it says is exact only for at most quadratic Hamiltonians (asserted, no reference given). (4) Lohmiller and Slotine, reply to (3), opening arXiv:2605.20443 v5: (3) confuses the time-dependent kernel computation with the Duru-Kleinert time-independent eigenwave equivalence, a fixed-energy stationary mapping (cited, not re-derived) with eigenwaves psi_k(q,t) = exp(-i E_k t/hbar) Psi_k(q); since the eigenwave does not depend on t', no chain rule in t'(q,t) arises and the density R(t'(q,t)) of (3) is not used; a harmonic time scaling is said always to exist (cited to Nash, not proved there), with proofs deferred to arXiv:2609.14480. (5) Lohmiller and Slotine, "Exact computation of quantum wave functions for nonlinear potentials", arXiv:2609.14480 v2 (2026-10-25): its abstract states that the earlier method requires the propagated classical square-root density along each stationary action path to be harmonic, with residual Bohm-like potentials otherwise to be removed by a time rescaling; it replaces the Hamilton-Jacobi equation by one with an added second-derivative term (its eq. 5, coefficient hbar/2m), with wave branches psi_j = exp(i phi_j/hbar); it notes that this equation is equivalent to the Schrodinger equation through a known inverse Hopf-Cole transformation; it reads the added term as the volumetric stress of a classical continuum, with real paths for an imaginary stationary action; it asserts that the Bohm potential is always zero in its Theorem 2 and that the construction differs from the Madelung form; it gives an eigenvalue procedure (its Theorem 3) and examples (a relativistic propagator, the harmonic oscillator, a nonlinear pendulum, two slits).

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

Record only. CAW-KERNEL-RESTRICTED-CLAIM states what the restricted reading would need, in the stationary form of (4) as well as the time-dependent form of (3); CAW-KERNEL-PROPAGATOR-EQUIVALENCE states what a kernel must satisfy to be the Schrodinger propagator.

## Source status

Read 2026-11-11 from the arXiv abstract pages of arXiv:2605.02621, arXiv:2605.20443 and arXiv:2606.05197, the HTML text of arXiv:2605.20443 v5 and of arXiv:2606.05197 v1. The HTML of arXiv:2606.05197 carries the date 2026-08-24 in its body while its abstract page lists only v1 of 2026-05-22. At that date arXiv:2609.14480 had not been read. The review of 2026-11-13 reread the September reply. On 2026-11-13 the publisher's PDF of the article (SHA-256 22a5d0b25715578d2a157cc89a790ef6692ee37adf170f2c6a2132952dffce95) and the PDF of arXiv:2609.14480 v2 (SHA-256 f58ca7c3abf6ed1166b6ed9c798944539a12a40ccf1f234d0563ca9acccf7418) were read in full; item (5) reports the second, and the printed Theorem 2.4, Lemma 3.1 and Theorem 3.2 of the first agree with the premise table of CAW-LEMMA-3-1-AS-STATED. Checked for (5), exact SymPy in one and three dimensions for constant mass and no vector potential (gaussian_normalised_counterexample_check.py): for an unspecified complex W, the Schrodinger residual of exp(i W/hbar) equals minus K\[W\] times the wave, K\[W\] = W_t + (grad W . grad W)/(2m) + V - (i hbar/2m) Lap W, where grad W . grad W = sum_j (d_j W)^2 is the complex bilinear square of the source's transpose form (no conjugation), and the identity fails without the last term (complex_action_equation_is_schrodinger_equation_1d_and_3d); with a conjugated square it fails on the oscillator ground state W = -hbar omega t/2 + i m omega x^2/2, where the bilinear form gives 0 and the conjugated form gives m omega^2 x^2 (complex_action_gradient_square_is_bilinear_not_hermitian); for W = phi - i hbar ln a with phi real and a \> 0, K\[W\] = (H + Q) - i hbar C/(2 a^2) with Q = -(hbar^2/2m)(Lap ln a + |grad ln a|^2) (complex_action_equation_splits_into_changed_pair_1d_and_3d). So for a real phase and positive amplitude the equation of (5) holds exactly when H + Q = 0 and C = 0, the pair of VAR-WAVE-EXACT-WITH-Q-LEAN; the term Q is carried by the imaginary part of the action. The passage from a wave to an action is local: psi = x + i y off the axis x = y = 0 solves the free equation and is nowhere zero, and the integral of d psi/psi around the axis is 2 pi i, so no single-valued W exists on that domain (nonvanishing_wave_need_not_have_single_valued_action). Not checked: the theorems of (5), its eigenvalue procedure, its examples, and its reading of the added term as a classical stress. Checked here: the chain rule of (3) eq. 2 holds for arbitrary R and T (composed_time_chain_rule, exact SymPy); it shows that Lap sqrt(rho) = 0 is not automatic for a composed amplitude, and does not by itself show that the stationary mapping of (4) fails. Vattay's statement that exactness needs an at most quadratic Hamiltonian concerns the full propagator; at the level of one branch, cubic_potential_exact_branch_2d is an exact branch in a quartic potential, which does not contradict a statement about propagators.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Python: `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

- file: [dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py](../../../../../../dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py)
- sha256 (`bytes`): `1a0c9b4351707966f8f73fc30378e6a5f84657af7b40d65ba1738dd4c4ccf63c`
- cited in: node.source, record TFQ-2636
- counts toward the grade: yes

### Python: `dag/derivations/evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py`

- file: [dag/derivations/evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py](../../../../../../dag/derivations/evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py)
- sha256 (`bytes`): `a8ba37f42fa47f369a9acb296e270f0184528f7e5f10756f26bf0a845edb6c0e`
- cited in: node.source, record TFQ-2636
- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md`

- file: [dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md)
- sha256 (`lf-normalised`): `a33c52be05163ae136accb2ec1e1ca27c585806683b3ab7b2e8802a53b1ebee5`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2636_caw_source_exchange_2026.md`

- file: [dag/derivations/20_continuum_interface/tfq_2636_caw_source_exchange_2026.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2636_caw_source_exchange_2026.md)
- sha256 (`lf-normalised`): `9cdc21254d80c5f9c4253c87c3da593aea959984bbc3c1a49fc5a77272ad9cfc`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2636
- counts toward the grade: no

### External sources

Named by the node; not in this repository and not checked here.

- `external:arxiv:2605.02621`
- `external:arxiv:2605.20443`
- `external:arxiv:2606.05197`
- `external:arxiv:2609.14480`

## Routes

Incoming (1):

- `CAW-R-SOURCE-EXCHANGE-2026` `RECORD_PARENT`: [CAW-LOHMILLER-SLOTINE-2026-SOURCE](CAW-LOHMILLER-SLOTINE-2026-SOURCE.md) (SOURCE_RECORD)

Outgoing (1):

- `CAW-R-KERNEL-RESTRICTED-CLAIM` `GAP_NO_DERIVATION`: [CAW-KERNEL-RESTRICTED-CLAIM](CAW-KERNEL-RESTRICTED-CLAIM.md) (OPEN)

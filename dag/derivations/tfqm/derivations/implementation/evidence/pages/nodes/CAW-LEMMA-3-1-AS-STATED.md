# CAW-LEMMA-3-1-AS-STATED

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `REFUTED`. Evidence grade: **E3**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> Lemma 3.1 of the source, read as printed (every branch wave sqrt(rho_j) exp(i phi_j/hbar) with phi_j solving Hamilton-Jacobi and rho_j any density transported by the classical continuity equation solves the Schrodinger equation exactly), is refuted. Counterexample 1: V = 0, momentum 0 and a Gaussian ensemble of initial positions (an ensemble Theorem 2.4 allows) with probability density rho_0 = exp(-x^2/2 sigma^2)/(sigma sqrt(2 pi)), of integral 1; phi = 0 and rho = rho_0 solve both classical equations, but the Schrodinger residual of sqrt(rho) is (hbar^2/8 m sigma^4)(x^2 - 2 sigma^2) (2 pi sigma^2)^(-1/4) exp(-x^2/4 sigma^2), nonzero; the exact free solution spreads, with |psi(0,t)|^2 = (2 pi sigma^2)^(-1/2) (1 + hbar^2 t^2/4 m^2 sigma^4)^(-1/2), while the construction keeps (2 pi sigma^2)^(-1/2). Counterexample 2, starting from constant amplitude and zero phase: with c = 3 lambda/2m, a = 1/(1 + c x t^2), phi = lambda t x^3 and V = -lambda x^3 - 9 lambda^2 t^2 x^4/2m solve both classical equations where 1 + c x t^2 \> 0, with a(x,0) = 1 and phi(x,0) = 0, and the Schrodinger residual is hbar^2 c^2 t^4 / (m (1 + c x t^2)^3) times the phase (18/125 at x = t = m = hbar = lambda = 1). This node does not decide Theorem 3.2: the source's branch construction integrates point-source kernels against initial data, and these data are not shown here to be admitted branches of that construction; see CAW-KERNEL-RESTRICTED-CLAIM.

## Grade

Evidence grade **E3** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 4
- cited Lean, Rust or Python symbols found in their in-repo files: 1
- distinct cited Lean declarations covered by a current replay receipt: 1
- counted in-repo runnable tests: 0
- counted in-repo Rust or Python files that are not tests: 2
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: add an in-repo Rust or Python runnable test (2 in-repo Rust or Python file(s) cited, none a test) and a recorded statement-match review

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

The counterexamples are SymPy witnesses on explicit real functions, not Lean theorems: a Lean witness needs Mathlib real analysis or a concrete differential ring. The verdict concerns the lemma as printed, not the authors' later restriction to point-source kernels (CAW-SOURCE-EXCHANGE-2026).

## Source status

Refuted for the printed, unrestricted reading by the Gaussian ensemble, checked in exact SymPy together with the Lean exactness criterion: the checks of gaussian_normalised_counterexample_check.py use the density of integral 1 (integral, both classical residuals, the closed form of the Schrodinger residual and that it is not zero, the path integral (2.6), the exact spreading solution with its density proved equal to the closed form for all x and t), and their run is recorded in gaussian_normalised_counterexample_receipt.json, and gaussian_ensemble_at_rest, gaussian_ensemble_fixed_momentum and gaussian_density_is_path_integral_2_6 in classical_action_wave_check.py use the amplitude exp(-x^2/4 sigma^2) without the normalizing constant. Premise correspondence (clause by clause in TFQ-2622): the Gaussian meets every printed premise of Lemma 3.1, namely H piecewise C2, phi the action field of Theorem 2.4 for one defined initial quantity (p_o = 0, positions drawn from an ensemble E), the density equal to the path integral (2.6) along the extremal paths (2.4), rho_0 normalized to integral 1, and the wave piecewise C2; so the refutation of the printed lemma rests on it alone. The constant-start evolution (constant_start_classical_evolution, constant_start_residual_closed_form, constant_start_density_is_path_integral_2_6) meets every premise except normalization of rho_0 = 1 on the whole line; it refutes exactness from Hamilton-Jacobi and continuity alone, and counts against the printed lemma only on the reading that the premises are local (a bounded interval with the walls of Definition 2.1, before reflected paths arrive), so as a source-specific refutation it is conditional on that reading. Revised 2026-11-11: Gaussian residual coefficient corrected from hbar^2/4 to hbar^2/8, second counterexample added, verdict on Theorem 3.2 withdrawn pending CAW-KERNEL-RESTRICTED-CLAIM, premise correspondence added. Revised 2026-11-12: the Gaussian density is stated with its normalizing constant; the earlier text gave rho = exp(-x^2/2 sigma^2), whose integral is sigma sqrt(2 pi), and marked the normalization premise as met; the residual and the spreading formula carry the constant (2 pi sigma^2)^(-1/4) and its square; a separate exact check of the normalized function was added.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Lean: `fm/lean/Math/Analysis/ClassicalActionWave.lean`

- file: [fm/lean/Math/Analysis/ClassicalActionWave.lean](../../../../../../../../fm/lean/Math/Analysis/ClassicalActionWave.lean)
- sha256 (`bytes`): `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb`
- cited in: node.lean, node.source, record TFQ-2625
- replay: `verified`
  - receipt [dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json) (module `ClassicalActionWave`): recorded sha256 `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json) (module `ClassicalActionWave`): recorded sha256 `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
  - receipt [dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json](../../../../../../dag/derivations/evidence/lean_receipts/classical_action_wave_lean_replay.json) (module `ClassicalActionWave`): recorded sha256 `bb70b0e2b5422e376cbcb29a6219c880adbbb6e3a207cc3d3ae9300ff2dc6afb` matches the current file; exit code 0; Lean None; Mathlib `-`; axiom audit passed: yes; axioms recorded: Classical.choice, Quot.sound, propext; only standard axioms: yes
- check: `cd lean4 && lake build ClassicalActionWave`

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `ClassicalActionWave.schrodinger_iff_amplitude_flat` | yes | yes | yes | Classical.choice, Quot.sound, propext | `#print axioms ClassicalActionWave.schrodinger_iff_amplitude_flat` |

- counts toward the grade: yes

### Python: `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

- file: [dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py](../../../../../../dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py)
- sha256 (`bytes`): `1a0c9b4351707966f8f73fc30378e6a5f84657af7b40d65ba1738dd4c4ccf63c`
- cited in: node.source, record TFQ-2625
- counts toward the grade: yes

### Python: `dag/derivations/evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py`

- file: [dag/derivations/evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py](../../../../../../dag/derivations/evidence/classical_action_wave/checks/gaussian_normalised_counterexample_check.py)
- sha256 (`bytes`): `a8ba37f42fa47f369a9acb296e270f0184528f7e5f10756f26bf0a845edb6c0e`
- cited in: node.source, record TFQ-2625
- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md`

- file: [dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2622_classical_action_waves_lohmiller_slotine_2026.md)
- sha256 (`lf-normalised`): `a33c52be05163ae136accb2ec1e1ca27c585806683b3ab7b2e8802a53b1ebee5`
- generated view: listed, not counted
- cited in: node.source
- counts toward the grade: no

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2625_caw_lemma_3_1_as_stated.md`

- file: [dag/derivations/20_continuum_interface/tfq_2625_caw_lemma_3_1_as_stated.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2625_caw_lemma_3_1_as_stated.md)
- sha256 (`lf-normalised`): `5e81356dfc02340a2769cfa82d4807c75a81ed1df6a0ba97e013b875936c2623`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2625
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/classical_action_wave/gaussian_normalised_counterexample_receipt.json`

- file: [dag/derivations/evidence/classical_action_wave/gaussian_normalised_counterexample_receipt.json](../../../../../../dag/derivations/evidence/classical_action_wave/gaussian_normalised_counterexample_receipt.json)
- sha256 (`lf-normalised`): `2dc9c60b33bac748bfd090a0f1ebc4cc90b1bf2249e4cc3ee358f475dc31eaf8`
- cited in: node.source
- counts toward the grade: yes

### External sources

Named by the node; not in this repository and not checked here.

- `external:doi:10.1098/rspa.2025.0413`

## Routes

Incoming (1):

- `CAW-R-LEMMA-3-1-AS-STATED` `COMPUTED`: [CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE](CAW-EXACTNESS-IFF-HARMONIC-AMPLITUDE.md) (PROVED_LEAN)

Outgoing (2):

- `CAW-R-LEMMA31-CONSTANT-START-LEAN` `DERIVED_LEAN`: [CAW-LEMMA31-CONSTANT-START-LEAN](CAW-LEMMA31-CONSTANT-START-LEAN.md) (PROVED_LEAN)
- `CAW-R-LEMMA31-GAUSSIAN-COUNTEREXAMPLE-LEAN` `DERIVED_LEAN`: [CAW-LEMMA31-GAUSSIAN-COUNTEREXAMPLE-LEAN](CAW-LEMMA31-GAUSSIAN-COUNTEREXAMPLE-LEAN.md) (PROVED_LEAN)

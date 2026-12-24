# [TFQ-2652] In Rust: the Schrodinger residual of the classical-action wave, decided exactly for the paper's cases

> **Stage**: `CONTINUUM_INTERFACE` | **Status**: `COMPUTATIONALLY_CHECKED`
> **DAG node**: `CAW-RESIDUAL-ENGINE-RUST`
> **Parent record**: `TFQ-2622`

**AuthorityEffect:** None.

Status: AI-drafted, awaiting human review.

## Statement

An exact Rust engine (Laurent polynomials with rational coefficients, no floating point) presents each case of the classical-action construction of Lohmiller and Slotine (Proc. R. Soc. A, 2026) by generators, a derivation table and relations, and decides whether the doubled Schrodinger residual 2 S[a e^{i phi/hbar}] / e^{i phi/hbar}, with S[psi] = i hbar psi_t + (hbar^2/2m) Lap psi - V psi, reduces to zero under the relations. It reproduces the verdicts of the twelve symbolic checks of the existing Python reference that it ports. Reduced to zero: point_source_1d, point_hole_3d, constant_amplitude_1d, oscillator_point_source_1d, free_kernel_2d, and cubic_potential_exact_branch_2d. Not reduced to zero, each with a rational witness point on the intended function where the residual is nonzero: gaussian_ensemble_at_rest, gaussian_ensemble_fixed_momentum, stationary_outgoing_radial_2d and constant_start_classical_evolution. The constant-start residual at x = t = m = hbar = lambda = 1 is 18/125 (undoubled), and two branches that satisfy both classical equations but are not exact (a = 2 + cos x and a = 2 - cos x, phi = 0, V = 0) have Schrodinger residuals that cancel in their sum. A resource limit or an arithmetic overflow is never reported as a verdict.

## Evidence

code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave (crate tfqm_classical_action_wave): cargo test passes in debug and release (95 tests; two ignored tests regenerate the recorded rows and the mutation receipt), clippy reports no warnings. The rows in dag/derivations/evidence/least_action/classical_action_wave_engine/rust_rows.jsonl are compared byte for byte with fresh output, and their flags with dag/derivations/evidence/least_action/classical_action_wave_engine/python_reference.json, the output of dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py. An adversarial review over five rounds recomputed the witness values and 18/125 with its own SymPy code; its last findings (two false passes on malformed presentations, a poison leak in pow, unbounded power cost, five surviving mutants) were fixed with a test each. Grade L4D. The replay harness (code/rust/sciences/physics/verification/least_action_replay/lib.rs) reran the default and ignored tests of this crate on 2026-11-11, all passing, and recorded the run, the toolchain, and the hashes of the crate sources, the expected outputs and the build inputs (the workspace Cargo.toml and Cargo.lock and the sources of the local governance crate) in dag/derivations/evidence/least_action/verification.json.

Lean:

- none

Rust:

- `code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/cases.rs::all_reports`
- `code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/cases.rs::run_case`
- `code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/wave.rs::residuals`
- `code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/cases.rs::constant_start_residual_closed_form`
- `code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/tests/reference_agreement.rs::rows_agree_with_the_python_reference`
- `code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/tests/reference_agreement.rs::recorded_rows_equal_fresh_output_byte_for_byte`

Files:

- Rust crate `code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave`
- rows `dag/derivations/evidence/least_action/classical_action_wave_engine/rust_rows.jsonl` and Python reference `dag/derivations/evidence/least_action/classical_action_wave_engine/python_reference.json`
- ledger `dag/derivations/evidence/least_action/classical_action_wave_engine/admissions.json`
- report `dag/derivations/evidence/least_action/classical_action_wave_engine/report.md`

## Limits

E-PRES (open, layer CS): each case is a presentation, not the function itself; that the presentation is realized by the intended function is admitted, so 'reduces to zero' means zero in every realization of the presentation, and 'not reduced to zero' means nonzero only through the witness point and E-PRES. The rule-order check is not a termination proof; termination comes from the step limit and the work budget. E-NOTPORTED (scope, open): 15 of the 27 Python checks are not ported (arbitrary-function identities, the path-integral densities, the time chain rule, the spreading Gaussian, the step barrier, the equal-amplitude and reflection-sign checks of Example 3.7 and the quaternion checks); their verdicts rest on the Python reference alone. The overclaim scanner checks this node against its Rust run record, dag/derivations/evidence/least_action/verification.json. Ledger: dag/derivations/evidence/least_action/classical_action_wave_engine/admissions.json.

The parent record, with the source and what each continuum step costs, is [tfq_2622_classical_action_waves_lohmiller_slotine_2026.md](tfq_2622_classical_action_waves_lohmiller_slotine_2026.md).

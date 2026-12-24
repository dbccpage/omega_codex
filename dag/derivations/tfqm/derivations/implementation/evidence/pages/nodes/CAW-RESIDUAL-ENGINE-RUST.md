# CAW-RESIDUAL-ENGINE-RUST

Stage: [CONTINUUM_INTERFACE](../stages/CONTINUUM_INTERFACE.md). Status: `COMPUTATIONALLY_CHECKED`. Evidence grade: **E2**. [Evidence map overview](../README.md). AuthorityEffect: None.

## Statement

> An exact Rust engine (Laurent polynomials with rational coefficients, no floating point) presents each case of the classical-action construction of Lohmiller and Slotine (Proc. R. Soc. A, 2026) by generators, a derivation table and relations, and decides whether the doubled Schrodinger residual 2 S\[a e^{i phi/hbar}\] / e^{i phi/hbar}, with S\[psi\] = i hbar psi_t + (hbar^2/2m) Lap psi - V psi, reduces to zero under the relations. It reproduces the verdicts of the twelve symbolic checks of the existing Python reference that it ports. Reduced to zero: point_source_1d, point_hole_3d, constant_amplitude_1d, oscillator_point_source_1d, free_kernel_2d, and cubic_potential_exact_branch_2d. Not reduced to zero, each with a rational witness point on the intended function where the residual is nonzero: gaussian_ensemble_at_rest, gaussian_ensemble_fixed_momentum, stationary_outgoing_radial_2d and constant_start_classical_evolution. The constant-start residual at x = t = m = hbar = lambda = 1 is 18/125 (undoubled), and two branches that satisfy both classical equations but are not exact (a = 2 + cos x and a = 2 - cos x, phi = 0, V = 0) have Schrodinger residuals that cancel in their sum. A resource limit or an arithmetic overflow is never reported as a verdict.

## Grade

Evidence grade **E2** (rules in the [overview](../README.md#evidence-grades)). The grade rates the evidence this checkout holds; it is separate from the status.

- counted in-repo evidence files: 13
- cited Lean, Rust or Python symbols found in their in-repo files: 6
- distinct cited Lean declarations covered by a current replay receipt: 0
- counted in-repo runnable tests: 2
- counted in-repo Rust or Python files that are not tests: 6
- recorded statement-match reviews that qualify: 0
- next step to raise the grade: replay a cited Lean declaration and record a receipt whose sha256 matches the current file (see dag/derivations/implementation/evidence/pages/README.md, Verify it yourself)

## Flags

None. Status and evidence are consistent under the rules in the overview.

## Imported structure

None recorded.

## Bottleneck

E-PRES (open, layer CS): each case is a presentation, not the function itself; that the presentation is realized by the intended function is admitted, so 'reduces to zero' means zero in every realization of the presentation, and 'not reduced to zero' means nonzero only through the witness point and E-PRES. The rule-order check is not a termination proof; termination comes from the step limit and the work budget. E-NOTPORTED (scope, open): 15 of the 27 Python checks are not ported (arbitrary-function identities, the path-integral densities, the time chain rule, the spreading Gaussian, the step barrier, the equal-amplitude and reflection-sign checks of Example 3.7 and the quaternion checks); their verdicts rest on the Python reference alone. The overclaim scanner checks this node against its Rust run record, dag/derivations/evidence/least_action/verification.json. Ledger: dag/derivations/evidence/least_action/classical_action_wave_engine/admissions.json.

## Source status

code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave (crate tfqm_classical_action_wave): cargo test passes in debug and release (95 tests; two ignored tests regenerate the recorded rows and the mutation receipt), clippy reports no warnings. The rows in dag/derivations/evidence/least_action/classical_action_wave_engine/rust_rows.jsonl are compared byte for byte with fresh output, and their flags with dag/derivations/evidence/least_action/classical_action_wave_engine/python_reference.json, the output of dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py. An adversarial review over five rounds recomputed the witness values and 18/125 with its own SymPy code; its last findings (two false passes on malformed presentations, a poison leak in pow, unbounded power cost, five surviving mutants) were fixed with a test each. Grade L4D. The replay harness (code/rust/sciences/physics/verification/least_action_replay/lib.rs) reran the default and ignored tests of this crate on 2026-11-11, all passing, and recorded the run, the toolchain, and the hashes of the crate sources, the expected outputs and the build inputs (the workspace Cargo.toml and Cargo.lock and the sources of the local governance crate) in dag/derivations/evidence/least_action/verification.json.

## Review

No recorded statement-match review.

## Evidence items

Items are grouped by file. "Counts" means the item counts toward the grade: the file is in this checkout, the citation is the node's own (or an exclusive record's), and the file is not a generated view. To list the axioms of a cited Lean declaration, build its module and run `#print axioms <name>` in a scratch file that imports it.

### Rust: `code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/cases.rs`

- file: [code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/cases.rs](../../../../../../../../code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/cases.rs)
- sha256 (`bytes`): `4d21d1e02cbc3d7033c4930a96c9ce9e0292f33d8c2303217141ccf5df57f409`
- cited in: node.rust, node.source, record TFQ-2652

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `all_reports` (rust_symbol) | yes | yes | yes | - | - |
| `constant_start_residual_closed_form` (rust_symbol) | yes | yes | yes | - | - |
| `run_case` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/laurent.rs`

- file: [code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/laurent.rs](../../../../../../../../code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/laurent.rs)
- sha256 (`bytes`): `bc594104dda98de5161566dd2acbf34f97775e7ee333eed258c7817192efb071`
- cited in: node.source
- note: no test is cited for this symbol; its crate is tfqm_classical_action_wave
- counts toward the grade: yes

### Rust: `code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/lib.rs`

- file: [code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/lib.rs](../../../../../../../../code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/lib.rs)
- sha256 (`bytes`): `58a453412e10c5b87ae16939e465f47920dc848d03b113203e41ebdc75b88aae`
- cited in: node.source
- note: no test is cited for this symbol; its crate is tfqm_classical_action_wave
- counts toward the grade: yes

### Rust: `code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/tests/reference_agreement.rs`

- file: [code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/tests/reference_agreement.rs](../../../../../../../../code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/tests/reference_agreement.rs)
- sha256 (`bytes`): `ae991889007db99e528b876336edff3736d286852afac396545f1fc8c446f417`
- cited in: node.rust, record TFQ-2652

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `recorded_rows_equal_fresh_output_byte_for_byte` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_classical_action_wave recorded_rows_equal_fresh_output_byte_for_byte` |
| `rows_agree_with_the_python_reference` (rust_test) | yes | yes | yes | - | `cd code/rust && cargo test -p tfqm_classical_action_wave rows_agree_with_the_python_reference` |

- counts toward the grade: yes

### Rust: `code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/wave.rs`

- file: [code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/wave.rs](../../../../../../../../code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/wave.rs)
- sha256 (`bytes`): `0ebf47b981869ec80369b5df11397ff134cab67b62bcd4aabfcb7513d03839ad`
- cited in: node.rust, node.source, record TFQ-2652

| Symbol | Counts | Found | Declaration form | Audited axioms | Check |
|---|---|---|---|---|---|
| `residuals` (rust_symbol) | yes | yes | yes | - | - |

- counts toward the grade: yes

### Rust: `code/rust/sciences/physics/verification/least_action_replay/lib.rs`

- file: [code/rust/sciences/physics/verification/least_action_replay/lib.rs](../../../../../../../../code/rust/sciences/physics/verification/least_action_replay/lib.rs)
- sha256 (`bytes`): `6ebddbd42120318140cd4b0cc6fb086b8002af99477a9b7a0d469e6b81956155`
- cited in: node.source
- note: no test is cited for this symbol; its crate is least_action_replay
- counts toward the grade: yes

### Python: `dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py`

- file: [dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py](../../../../../../dag/derivations/evidence/classical_action_wave/checks/classical_action_wave_check.py)
- sha256 (`bytes`): `1a0c9b4351707966f8f73fc30378e6a5f84657af7b40d65ba1738dd4c4ccf63c`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/20_continuum_interface/tfq_2652_caw_residual_engine_rust.md`

- file: [dag/derivations/20_continuum_interface/tfq_2652_caw_residual_engine_rust.md](../../../../../../dag/derivations/20_continuum_interface/tfq_2652_caw_residual_engine_rust.md)
- sha256 (`lf-normalised`): `acf446d9ffc1fede182892da6fcb02424dfd827fa4d99a6a9d846f717a802c17`
- generated view: listed, not counted
- cited in: node.source, record TFQ-2652
- counts toward the grade: no

### Documents and data: `dag/derivations/evidence/least_action/classical_action_wave_engine/admissions.json`

- file: [dag/derivations/evidence/least_action/classical_action_wave_engine/admissions.json](../../../../../../dag/derivations/evidence/least_action/classical_action_wave_engine/admissions.json)
- sha256 (`lf-normalised`): `5fe8c0d14165f1a3fe5677894047ff98fe00add9863440a497516f6ea893be4a`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/classical_action_wave_engine/mutation_receipt.json`

- file: [dag/derivations/evidence/least_action/classical_action_wave_engine/mutation_receipt.json](../../../../../../evidence/least_action/classical_action_wave_engine/mutation_receipt.json)
- sha256 (`lf-normalised`): `6e40dfb74e61e26c0360db750b998ee388b51c15f14ddc0c58d32e6101c95612`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/classical_action_wave_engine/python_reference.json`

- file: [dag/derivations/evidence/least_action/classical_action_wave_engine/python_reference.json](../../../../../../evidence/least_action/classical_action_wave_engine/python_reference.json)
- sha256 (`lf-normalised`): `846c4b6bdb12c5f1edd8c9629b902cd30adfbd1d1d9c129a99b6ddd7c48df822`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/classical_action_wave_engine/report.md`

- file: [dag/derivations/evidence/least_action/classical_action_wave_engine/report.md](../../../../../../dag/derivations/evidence/least_action/classical_action_wave_engine/report.md)
- sha256 (`lf-normalised`): `cfa9cd3d857115b75d6d9cc91193b490e06507a1bf839f69b80e284bcd16bf44`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/classical_action_wave_engine/rust_rows.jsonl`

- file: [dag/derivations/evidence/least_action/classical_action_wave_engine/rust_rows.jsonl](../../../../../../evidence/least_action/classical_action_wave_engine/rust_rows.jsonl)
- sha256 (`lf-normalised`): `f323052bb3965498759e90b3977e71585713a53ed7fc4e3270854b3a42dcff07`
- cited in: node.source
- counts toward the grade: yes

### Documents and data: `dag/derivations/evidence/least_action/verification.json`

- file: [dag/derivations/evidence/least_action/verification.json](../../../../../../dag/derivations/evidence/least_action/verification.json)
- sha256 (`lf-normalised`): `9bdf0e8d4721fc3baec15280a0946ad919a802fec254601cc35edbb5a0e04c93`
- cited in: node.source
- counts toward the grade: yes

### External sources

Named by the node; not in this repository and not checked here.

- `external:doi:10.1098/rspa.2025.0413`

## Routes

Incoming (1):

- `CAW-R-RESIDUAL-ENGINE-RUST` `COMPUTED`: [CAW-LOHMILLER-SLOTINE-2026-SOURCE](CAW-LOHMILLER-SLOTINE-2026-SOURCE.md) (SOURCE_RECORD)

Outgoing (0):


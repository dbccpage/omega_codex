# Physics

The Rust physics area is rooted here. Quantum topics live beneath
[quantum_physics](quantum_physics/Cargo.toml); general relativity lives beneath
[relativity/general_relativity](relativity/general_relativity/Cargo.toml).

The quantum library groups states, observables, measurement, foundations,
dynamics, channels, information, computing, many-body systems, matter,
scattering, gravity, representations and verification into subject folders.

Existing Cargo package names remain in use. The workspace manifest supplies
their new locations. Rust module declarations point directly to the grouped
source files.

## Quantum packages

| Subject | Package manifest |
| --- | --- |
| Core QM | [engine_quantum_physics](quantum_physics/Cargo.toml) |
| Electrodynamics | [omega_qed](quantum_physics/electrodynamics/Cargo.toml) |
| Chromodynamics | [omega_qcd](quantum_physics/chromodynamics/Cargo.toml) |
| Majorana models | [engine_majorana](quantum_physics/majorana/Cargo.toml) |
| Fermion sign problem | [tfqm_fsp](quantum_physics/fermion_sign_problem/Cargo.toml) |
| MUB applications/research | [omega_mub](quantum_physics/mub/Cargo.toml) |
| Gleason verification | [tfqm_gleason_checks](quantum_physics/verification/gleason_checks/Cargo.toml) |

## Mathematical providers and chemistry

General operator, spectral and norm mathematics lives in
[functional/operator_theory](../../functional/operator_theory/mod.rs).
Scalar and circle arithmetic lives in algebraic_fields and number_theory;
category, fusion, probability and solver routines live in their math crates.

Quantum chemistry lives in
[chemistry/quantum](../chemistry/quantum/quantum_chemistry.rs), applying QM
to molecular structure and dynamics. Chemical application code stays with
chemistry.

## Relocation record

The [discipline ledger](../../physics_inventory/relocation_map.jsonl) records
the first relocation; the
[flattening ledger](../../physics_inventory/flattening_map.jsonl) maps those
intermediate locations to the final folders. The DAG evidence checker and
Atlas use both ledgers to look up recorded paths. The original inventory,
migration scripts, and validation report are available at the
[publication commit](https://github.com/dbccpage/omega_codex/tree/f93c3b893ced4b0ba0b20ea955aa6211a51a95dd/code/rust/physics_inventory).

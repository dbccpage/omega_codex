# Majorana Rust Crate Canonical Home

**AuthorityEffect:** None.

All canonical Majorana GF(2), Kitaev ring, Fock/Clifford, Ising $\mathbb{Q}(\zeta_{16})$, and LP weak-duality Rust modules and integration tests now live in the workspace crate [engine_majorana](../../../../code/rust/sciences/physics/quantum_physics/majorana/Cargo.toml) (`code/rust/sciences/physics/quantum_physics/majorana/`). The standalone replay binary source remains in [readout_replay.rs](readout_replay.rs).

Run the canonical Rust test suite from the repository root with:

```powershell
cargo test --offline --manifest-path code/rust/Cargo.toml -p engine_majorana
```


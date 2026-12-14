# OWE-4264 Audit Note: `authorization_an_incompleteness_theory` Reconciliation and `tfqm_auth_incompleteness` Replay Repair

- **Target Obligation:** `OWE-4264` (`INTAKE-4264` — `AIT-G3: concrete SHA-256 replay packet with 23 unit cases and 21 rejected mutations`)
- **Base Revision:** `88071094e379586a2707d34142caa96729ffabad`
- **External Source Audited (Read-Only):** `C:\.ana\authorization_an_incompleteness_theory` (42 files)
- **Audit Receipt:** [`atlas/papers/007_computation_and_information/000_aleph_to_computation/witnessed_difference_erasure/evidence_packets_sources.md`](../../../atlas/papers/007_computation_and_information/000_aleph_to_computation/witnessed_difference_erasure/evidence_packets_sources.md#evidence-auth-incompleteness-audit-json)

## 1. 42-File LF-SHA-256 Reconciliation Against `29_computation`

All 42 files in `C:\.ana\authorization_an_incompleteness_theory` were hashed (LF-normalized SHA-256) and compared against `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/` and `dag/derivations/integration/recovered_sources/2026-11-06-authorization-incompleteness/`:

- **All 11 `.lean` files (79 theorems) are accounted for in Omega Codex:**
  - `10/11` `.lean` files are LF-SHA-256 identical verbatim in the repository archive.
  - `1/11` (`formal/primitive_difference_p0_bridge.lean`) differs only by the namespace rename `GrokPdNight20260814` $\to$ `ProjectionFiber`.
  - All 79 theorems are already reconstructed core-only in Lean 4.33.0 across `DER-188` (`DiagonalHalting.lean`), `DER-189` (`AuthorizationBoundary.lean`), and `DER-190` (`AuthorizationMachines.lean`). No theorem required re-import.
- **Full 42-file breakdown:** `25` verbatim LF-SHA-256 matches, `13` archived with recovery banners / namespace or `002_projection_obstruction/` path updates, and `4` non-theorem support logs absent (`authorization_incompleteness_theory_change_log.md` and three `_support/*` files, carrying no claims beyond the archived v0.14 ledger).

## 2. Repair of `tfqm_auth_incompleteness` (`AIT-G3` SHA-256 Replay Packet)

The existing Rust workspace member `code/rust/src/auth_incompleteness/` (`tfqm_auth_incompleteness`) failed prior to repair for two concrete reasons:

1. Four Rust source/test files (`replay_packet.rs`, `carrier_candidates.rs`, `lib.rs`, `tests/replay_packet.rs`) still pointed to pre-consolidation `atlas/archive/papers/foundations/authorization_incompleteness/` instead of `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/`.
2. `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/reconstructed/lean-toolchain` (exact bytes `leanprover/lean4:v4.32.2\n`, SHA-256 `2bdc48adfa58d0017e538a0ad117c5d73d35deec879978f909406a80c8037273`) had been dropped in commit `f12fe4721`.

Updating those four Rust paths and restoring the exact LF `lean-toolchain` restored the full offline test suite:

- Command 1 (offline unit & integration tests): `cargo test --offline --manifest-path code/rust/Cargo.toml -p tfqm_auth_incompleteness`
  - Result: **32 passed, 0 failed** (`carrier_candidates`: 8/8; `replay_packet`: 24/24, covering all 23 replay cases and 21 rejected tamper mutations).
- Command 2 (explicit formal Lean replay—required because `formal_replay_of_bound_original_lean_files` returns early if `elan` is absent):
  - `elan --version` -> `elan 4.1.2 (58e8d545e 2025-05-26)`
  - `code/rust/target/debug/auth_incompleteness_replay.exe --formal-replay` (uses `DEFAULT_TOOLCHAIN = "leanprover/lean4:v4.35.0"`)
  - Result (exit `0`): `"verification_status": "verified"`, `"formal_replay": "pass"`, `"terminal": "open"`, saved with the additional run metadata `elan_version` and `formal_replay_toolchain` in [`atlas/papers/007_computation_and_information/000_aleph_to_computation/witnessed_difference_erasure/evidence_packets_sources.md`](../../../atlas/papers/007_computation_and_information/000_aleph_to_computation/witnessed_difference_erasure/evidence_packets_sources.md#evidence-auth-incompleteness-formal-replay-json).

## 3. Why `OWE-4264` Remains Open Under `validate_derivation_dag`

Under `code/rust/src/checks/checks_g03/src/validate.rs` (line 860), marking an `OWED` node `DISCHARGED_PROOF_OBLIGATION` requires an incoming `extends_to` edge from a `DERIVED` node carrying verified Lean theorems, and `resolve_runner` does not yet wire `code/rust/src/auth_incompleteness/tests/replay_packet.rs`. Rather than weakening that gate or overclaiming that `DER-190`'s abstract Lean replay theorems check concrete SHA-256 bytes, `OWE-4264` stays `OPEN_PROOF_OBLIGATION` with its repaired Rust replay packet and audit receipt linked here.

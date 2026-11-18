# Retired code (custody only)

AuthorityEffect: None. Nothing here is part of the derivation path (`dag/`, `lean4/`, `code/rust/`), and nothing here is executed by CI.

| Path | Origin | Status |
|---|---|---|
| `operations_swarm/` | `code/operations/swarm/` (Python swarm runtime) | Historical source for LGGR-C32–C36. The claims are checked by the Rust ports `code/rust/src/selectors.rs`, `chain.rs` and `canon.rs`. |
| `audit_rnd2.py` | repository root | Does not run (imports the absent `verify_cf2n`). It certified the GHZ rnd2 LP values behind LGGR-C28. Porting those certificates to Rust is LGGR-O04, which is still open. |
| `PROJECT_volume_viii_plan.md` | `PROJECT.md` | Historical Volume VIII Python application plan. |

These files are pending relocation to Omega Engine. They were moved on 2026-11-16 with their bytes unchanged (`git mv`).

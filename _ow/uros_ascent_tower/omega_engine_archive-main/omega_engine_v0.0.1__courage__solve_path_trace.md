# Solve Path Trace (Current vs Textbook Delta)

## Current call graph from `solve.py`

```text
run(...)
  -> SolvePipeline.execute()
     -> _init()
     -> act_perception()
     -> act_retinue()
     -> act_prm_gate()            [unless plain_mode]
     -> act_margarita()           [unless plain_mode]
     -> act_everett()             [unless plain_mode]
     -> act_escalation()          [unless plain_mode]
     -> act_healing()
     -> act_consecration()
     -> act_verdict()
     -> act_intern()
     -> act_abadonna()
     -> _write_narrative()
```

Source: `anomalon_kernel/courage/application/solve.py:783-801`.

## Per-act bridge dependencies and parity

| act | expected bridge symbols in `solve.py` | observed implementation | parity status | missing link |
|---|---|---|---|---|
| Act I: perception | `perceive`, `rs_out_prompt_verbose`, `sbe_density_matrix`, `courage_evaluate_holography` | `sbe_density_matrix` + `courage_evaluate_holography` exist in adapters; `perceive` exists only as non-exported runtime fn; `rs_out_prompt_verbose` missing | Partial/Missing | Active PyO3 module registration absent; one symbol absent |
| Act II: retinue | `tower_projection`, `semantic_feature_vector`, `lefschetz_from_sign_field`, `everett_branch_and_heal` | `semantic_feature_vector` exists in courage bridge; others missing | Missing-heavy | Need tower/lefschetz/everett callable APIs |
| Act II/III: PRM gate | `semantic_feature_vector`, `courage_evaluate_geodesic_prm`, `sbe_density_matrix` | All three exist in adapters | Partial | Not registered in active `src/lib.rs` |
| Act IV: Margarita | `courage_static_analysis` | Exists in courage bridge + Python fallback in act | Partial | Bridge not registered; fallback masks failure |
| Everett amplification (late) | `everett_branch_and_heal`, `semantic_feature_vector` | Only semantic vector exists | Missing | No callable Everett API |
| Act escalation | `sbe_density_matrix`, `courage_ablation_study`, `courage_rotation_hint`, `courage_hamiltonian_antibodies` | All exist in courage/SBE bridge files | Partial | Bridge wiring absent |
| Act healing | `sbe_density_matrix`, `courage_extract_mgo`, `courage_evaluate_holography`, `courage_torsion_ratio` | All exist in bridge files | Partial | Bridge wiring absent |
| Act consecration | `courage_consecration_gate` | Exists in courage bridge | Partial | Bridge wiring absent |
| Act intern | `courage_motif_mining` | Exists in courage bridge | Partial | Bridge wiring absent |
| Error routing in multiple acts | `MathPreconditionError`, `ResourceLimitError`, `OmegaException` | Defined in `error_bridge.rs` | Partial | Exceptions not registered in active module init |

## Textbook-vs-code registration delta

Textbook claims broad registration in Appendix A:
- `anomalon_core` module
- registration of perceive/rs_out_prompt*/SBE/solve router/everett/lefschetz/tower/courage bridge.

Observed code:
- `anomalon_kernel/omega_core/src/lib.rs` defines module `omega_core`.
- Active `#[pymodule]` only adds `hello`.
- No invocation of `courage_bridge::register_pyo3`, `symmetry_breaking_engine::register`, or `error_bridge::register_exceptions`.

Result:
- Current solve call graph is structurally present in Python.
- Rust-backed behavior is mostly disconnected at module-export boundary.

## Delta classification summary

- Fully active in solve path: narrative/intern/file bookkeeping only.
- Recoverable by wiring (Tier A): most courage + SBE bridge functions and typed exceptions.
- Requires recovery/redesign (Tier B/C): `tower_projection`, `lefschetz_from_sign_field`, `everett_branch_and_heal`, `rs_out_prompt_verbose`, typed verdict contract.

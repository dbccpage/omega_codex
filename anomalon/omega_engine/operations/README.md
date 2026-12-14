# Omega Engine Operations

AuthorityEffect: None.

Package: `anomalon.omega_engine.operations`. Importing this package also registers the names `omega_engine_operations` and `omega_engine.omega_engine_operations` on `sys.modules`. A cold `python -m omega_engine_operations` does not load this package.

The design index for the bounded contexts is [`../../opops/_design_docs/README.md`](../../opops/_design_docs/README.md).

## Folders

| Folder | Role |
| --- | --- |
| `controllers/` | Request controllers |
| `documentation/` | CI tier notes, repair notes, and legacy scoring records |
| `domain/` | Gate catalog, receipts, and domain values |
| `entrypoints/` | Local CI entry scripts |
| `evidence/` | Checked evidence bundles |
| `frontend/` | CLI and former control-plane front ends |
| `infrastructure/` | CI, packaging, and host adapters |
| `operations/` | Nested operations corpus |
| `receipts/` | Run receipts |
| `tests/` | Package tests |
| `use_cases/` | Job, Lean, paper, packaging, and CI use cases |

`omega_engine_dependency_graph.html` is a generated graph at this package root.

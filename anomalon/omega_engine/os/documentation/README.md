# Operating system folder map

AuthorityEffect: None.

The live package is `anomalon/omega_engine/os`, imported as `anomalon.omega_engine.os`. The package README is [`../README.md`](../README.md). Architecture decisions are in [`../../../oeos/_design_docs/README.md`](../../../oeos/_design_docs/README.md). Images are in [`../../../oeos/_images/README.md`](../../../oeos/_images/README.md).

## Folders

| Folder | Role |
| --- | --- |
| `adapters/` | Host, OEWAS, prompt-civilization, Rust, and security adapters |
| `application/` | Task lifecycle and ports |
| `domain/` | Task, route, receipt, experience, and arena values |
| `entrypoints/` | Loopback API, CLI, and daemon |
| `infrastructure/` | SQLite stores, migrations, encrypted CAS, and checkout lease |
| `tests/` | Package tests |
| `documentation/` | This folder map |

`architecture_fitness.py` and `composition.py` sit on the package root.

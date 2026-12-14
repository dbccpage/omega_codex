# Woland shared adapters

AuthorityEffect: None.

Package: `anomalon.omega_engine.woland`. This folder holds the shared provider adapters used by the versioned trees. It does not hold a version's run receipts.

| File | Role |
| --- | --- |
| `providers.py` | NVIDIA NIM, Gemini, OpenRouter, and optional Fugu chat adapters |
| `test_providers.py` | Router tests that open no socket |

Version trees sit beside this folder, not inside it:

| Folder | Role |
| --- | --- |
| `../woland_v001/` | v001 API, stages, fixtures, and dry-run tests |
| `../woland_v002/` through `../woland_v012/` | Later version run folders |
| `../woland_versions/` | Roadmap and cross-version run notes |

New Woland Rust is not this Python package. Intelligence-community run output stays in `anomalon/intelligence_community/woland/`.

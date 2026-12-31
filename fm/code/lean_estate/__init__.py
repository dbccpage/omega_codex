"""lean_estate: one application for the FM Lean estate (fm/lean).

AuthorityEffect: None. Nothing here certifies Lean elaboration or kernel checking.

Layers (dependencies point inward only, same names as AlephIR):

- ``lean_estate.domain``: entities and value objects, no I/O.
- ``lean_estate.use_cases``: orchestration against ports (``use_cases.ports``).
- ``lean_estate.infrastructure``: file system, JSON/JSONL stores, SQLite scratch,
  git subprocess, AlephIR import-parser adapter, resource meter.
- ``lean_estate.entrypoints``: command line and composition root.

Run from fm/code: ``python -m lean_estate --help``.
"""

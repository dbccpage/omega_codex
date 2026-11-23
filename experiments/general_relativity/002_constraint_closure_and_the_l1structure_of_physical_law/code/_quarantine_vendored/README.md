# Quarantine — nested monorepo dumps (not PROD)

AuthorityEffect: None.

Any accidental nested `code/omega_engine` copies of the monorepo solver stack
belong here (or under `omega_engine_shadow/`), never as a live import path.

This PR intentionally does **not** ship multi-megabyte vendored trees.
If a dump reappears on a shared checkout, move it under this directory and
import monorepo crates instead.

Canonical Regge toy: `004_projection_obstruction/021_dewitt_superspace_case_study/code/`.

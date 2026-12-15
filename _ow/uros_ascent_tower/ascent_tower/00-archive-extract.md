# Omega Engine v0 archive extract

AuthorityEffect: None. This note records an extraction. It is not a
mathematical claim and it does not change any Lean or Rust source.

## The zip was intact

`C:\Users\a343o\source\repos\omega_codex_1\_ow\omega_engine_archive-main.zip`

- Size: 329,688,206 bytes. Last write: 2026-11-15.
- Local header `PK\x03\x04` and end-of-central-directory `PK\x05\x06`
  agree. Both entry counts are 21,648.
- Zip comment, 40 bytes: `1c98ea7b9bb1fd76a987dd29753973699e055cb5`.
- No encrypted members. Compression is store or deflate only.
- .NET `ZipFile.OpenRead` opened the central directory on the first try.

The failure mode is path length, not a broken archive. Seven member
names are longer than 240 characters. The longest full path after
extract is 343 characters, under
`omega_engine_v0.0.0\.cognition\.anomalon_problem_sets\`.
`LongPathsEnabled` is already 1 on this machine. Extraction still
used the `\\?\` prefix so those ANA problem and solution files landed.

## Extract result

Destination, prefix `omega_engine_archive-main/` removed:

`C:\Users\a343o\source\repos\omega_codex_1\_ow\omega_engine_archive-main`

| Tree | Files |
| --- | ---: |
| `omega_engine_v0.0.0` | 3,555 |
| `omega_engine_v0.0.1` | 3,909 |
| `omega_engine_v0.0.2` | 3,528 |
| `omega_engine_v0.1.0` | 7,192 |
| `uros_ascent_tower` | 69 |
| `.gitignore` | 1 |

Written 18,254 files, 3,393 directory entries, 0 skipped, 0 failures.
Log: `C:\Users\a343o\AppData\Local\Temp\omega_engine_v0_extract.log`.

`omega_engine_v0.1.0\last_full_postgres_db_bak` was extracted with the
rest. It is a database dump. This note does not read it and does not
treat it as a specification.

## How this relates to the flattened tree

The already-unpacked tree at
`_ow\omega_epistemic\omega_engine_v0` is a working subset of this
archive, not a fifth version:

- `src` is `omega_engine_v0.0.0\omega_core\src`
  (`src\catkit\anomalon.rs` occurs once, at that path).
- `application` and `omega_py` sit at the v0.0.0 root.
- `lambda-engine` is `omega_engine_v0.0.0\.vault\.ooutwire\lambda-engine`.
- `ascent_tower` is the sibling `uros_ascent_tower`.

v0.0.0 also contains material the flattened tree does not:
`domain` (328 paths), `lean4` (47 paths), `docs`, `.intelligence`,
`.cognition`, `.agents`, `.skills`, `.sprints`, `infrastructure`,
`frontend`, and `omega_engine.yaml`.

Later trees in the same zip:

- v0.0.1 adds root notes on a courage pipeline, an epistemic immune
  system, tower projection, and a unified trace, plus a `courage` tree.
- v0.0.2 is mostly `legacy_oe`, plus
  `OMEGA_SWARM_DEEP_DIVE_REPORT.md` and
  `omega-contract-v1-design-review.md`.
- v0.1.0 is the largest tree: `omega_core`, `omega_engine_py`,
  `obstruction_engine`, `courage`, and `.canon`.

The per-tree reviews are written beside this note by separate readers.
They are not in this file.

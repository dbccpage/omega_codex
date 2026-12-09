# Archive only

Status: reference archive. Authority effect: None.

`code/rust/anomalon/` (including `omega_engine/` and `crates_rs/`) is a read-only archive. Its contents will be picked apart and rebuilt elsewhere in this repository.

Terms for this folder:

- Nothing here is built, tested, or gated. `code/rust/Cargo.toml` lists `anomalon` under `exclude`, and no gate, workflow, or default member names a path here.
- `crates_rs/Cargo.toml` still declares its own workspace root, so running `cargo` from inside `crates_rs/` would try to build it. Do not run it. Several members it lists are not checked in.
- Rebuilt code goes under `code/rust/` or `src/rust/` with its own tests. Cite this folder only as a source revision.

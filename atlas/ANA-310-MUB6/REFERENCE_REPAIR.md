# Reference repair ledger (2026-12-15)

Link targets and repository paths that resolve to a pre-move `006_mub` file or directory were retargeted. Credit sentences were not rewritten.

## Edited

Markdown links, backtick paths, `sources.yaml` repository paths, and `evidence/SHA256SUMS` rows whose path is in `PATH_MAP.tsv`. A few basename links that still said `lean4/MUB/<file>` were pointed at `implementation/lean4/<file>` where that file is the only tracked copy. Manuscript links of the form `research/<file>` were pointed at `notes/research/<file>` where that file is the only tracked copy. The standalone Rust instructions now name `implementation/code/`.

## Left unchanged

- `attribution_and_licenses.md` — credit and license prose. Its locators still use pre-move paths (`kits/`, `code/`, `lean4/`, `documentation/`, `manuscript/`).
- `PROVENANCE_AND_CREDITS.md`, `PROVENANCE_LINES_BEFORE.tsv`, and `PATH_MAP.tsv` — the freeze. Quotes still name pre-move paths.
- `notes/monograph_disposition.jsonl` — PIN rows under `experiments/mub_derivations/`, not `006_mub` paths. The bijection checker was not rerun.
- `verification/kits/**` — internal kit paths and signed manifests.
- `archive/originals/**` — byte archive.
- `implementation/code/Cargo.toml` — members are paths inside the package (`rust/lib.rs`).
- Lean `import` lines — module names, not filesystem paths.
- Historical GitHub tree URLs that pin a commit, including the `mub6` tree at `80a49ad5`.
- External pointers such as `code/rust/math/mub/src/` and `../../code/rust/math/mub/README.md`.
- Untracked zip names under `verification/kits/` (`boundary.zip`, `d10-wall-extension.zip`, `mub-five-seed-replay.zip`, and the other one-equator kit zips). The links were retargeted; the blobs are not in git.
- `kits/one-equator-three-axes/proofs/T1-center-proof.zip` — the `proofs/` directory has no tracked files, so the link was not retargeted.
- `code/crates/omega-comparison/`, `code/docs/omega-comparison-provenance.md`, `code/docs/local-witness.md`, and `implementation/lean4/reference/README.md` — no tracked file of that name.
- Prompt notes `research/quantitative-gap/prompts/` still say `../paper.md` and `../kits/one-equator-three-axes/README.md`. Those relatives were already one directory off before the move.
- The [restructuring plan](https://github.com/dbccpage/omega_codex/blob/ac170518b585fd29e5b1bf38f7f1ce369fdd08aa/_ow/arlo/006-mub-restructuring-20261215/006_mub_larger_restructuring_plan.md) under the former `_ow/arlo/` directory keeps the pre-move paths on purpose.

## Counts at `85990a0f04`

`git ls-tree` had 4,673 files. The freeze added three files (4,676). The move removed 27 approved duplicates. The tracked file count after the move is 4,649, before this ledger.

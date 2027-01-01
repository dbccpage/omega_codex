# Woland-in-Moscow migration — Slice 0 baseline (WIM-0)

**AuthorityEffect:** None.

Pin: `41809f6f4b124ba9cf215e7811f7e86940cf65a5` (main, 2027-01-01, "Remove
non-core skills from .agents/skills (#1956)"). This branch
(`arlo/woland-migration-wim1`) was cut from that head; the plan's source
baseline was `9a524760`, two merges earlier. Method: `git ls-files` /
`git grep` census on a blob-filtered clone of that exact head (counts are
tree-exact); cargo gates run on the checked-out working tree of the same
head. Evidence class per section is stated inline.

## Active binaries and callers (manifest inspection + git grep)

| Package | Binaries | Notes |
| --- | --- | --- |
| `_v0` (`src/omega_engine_v0`) | `_v0`, `omega_engine` (White Barn) | Library + both bins preserved by WIM-1. |
| `omega_engine_v0_runtime` (`src/omega_engine_v0_runtime`) | `omega-v0` | Depends on `_v0` by path `../omega_engine_v0`. |

Callers outside the two crates: `git grep -l 'omega_engine_v0_runtime'`
outside `src/omega_engine_v0*` returns exactly 1 file,
`src/alephir/Cargo.toml` — and there it is only a comment naming the
workspace root, not a dependency. No other tracked caller of the runtime
package or the `omega-v0` binary name was found at this head.

## Tracked Rust outside `src/` (git ls-files, tree-exact)

Total tracked `.rs`: 8,331 — 3,567 already under `src/`, 4,764 outside.

| Top-level tree | `.rs` files | Cargo.toml files | Destination per plan |
| --- | ---: | ---: | --- |
| `omega_engine` (all 3,140 are in `crates_rs`) | 3,140 | 54 | Seven named packages → `src/omega_engine_v0_runtime/crates/` (Slices 1a+); archive deleted only at Slice 7. |
| `atlas` | 1,270 | 34 | Supported code/tests relocate under `src/`; Lean stays in place (Slice 7 disposition). |
| `experiments` | 336 | 9 | SG0 fixtures get a stable `src/`-side fixture path before `experiments/sg0` retires. |
| `dag` | 18 | 1 | Disposition at Slice 7. **Not touched by this PR** (parallel DAG-renovation work). |

## The seven archive crates at the pin (git ls-files counts)

All live under `omega_engine/crates_rs/`; archive root `[workspace.package]`
resolves every one to version `0.1.0`, license
`PolyForm-Noncommercial-1.0.0` unless the crate overrides it.

| Crate | Files | Sibling tests (`crates_rs/tests/<crate>`) | Destination |
| --- | ---: | ---: | --- |
| `omega_operad_theory` | 37 | 9 files | `src/omega_engine_v0_runtime/crates/omega_operad_theory` — **restored in this PR (WIM-1a)**, tests moved inside the crate |
| `omega_operad_canon` | 9 | 0 (its tests live inside the crate) | `src/omega_engine_v0_runtime/crates/omega_operad_canon` — **restored in this PR (WIM-1a)** |
| `omega_operads` | 15 | 20 files | next restore slice |
| `omega_symbol_game_runtime` | 80 | 27 files | after `omega_operads` |
| `omega_woland` | 128 | 140 files | after the game runtime |
| `omega_symbol_game` | 131 | 54 files | facade, after Woland |
| `omega_woland_bench` | 29 | 12 files | last; kept out of the production closure |

## Findings that change the plan's assumptions

1. **`omega_types` has no owner under `src/`.** At this head its only owner
   is `omega_engine/crates_rs/omega_types`, which itself path-depends on
   archive `omega_policy`, `omega_functional` and `omega_kernel`.
   WIM-1a therefore repoints `omega_operad_canon`'s `omega_types` path at
   the archive crate (documented in that manifest). Restoring
   `omega_types` under `src/` is a prerequisite for Slice 7 and needs its
   own slice/task; it was outside WIM-1a's allow-list.
2. **The archive chain needs rustc ≥ 1.87.** Archive sources use
   `unsigned_is_multiple_of` (stable in 1.87); with the default 1.85
   toolchain the canon gate fails to compile `omega_combinatorics` /
   `omega_category_theory` (E0658). All product gates in this PR were run
   with cargo/rustc **1.90.0** (installed under `~/.rustup`). WIM-1's two
   zero-dependency crates also pass under 1.85. `src/Cargo.lock` pins
   `uuid` to 1.26.0 (the archive lock's version; the fresh resolution
   1.30.1 requires rustc 1.89).
3. **Pre-existing test failure, not caused by the move:**
   `omega_operad_theory --test colour_catalog_pins` is 4/5.
   `every_declared_extension_is_used_where_it_says` reads
   `omega_engine_woland/tests/mub6/prompt_01_mub6_generic_cover.yaml`,
   which does not exist at this head (`git ls-files` for
   `omega_engine_woland/tests/mub6/*` is empty), so the test cannot pass
   on any complete checkout of the baseline. It is outside the WIM-1a gate
   (which runs `canonical_parity` for theory) and is recorded here for the
   `omega_operads` slice, whose catalog work owns it.

## Lanes

| Lane | Status | Evidence |
| --- | --- | --- |
| Cargo (offline crates: `_v0`, runtime) | available | gates in the PR body, cargo 1.85.0 and 1.90.0 |
| Cargo (registry deps: theory/canon chain) | available | crates.io downloads succeeded during metadata/lock generation, 2027-01-01 |
| Lean 4.35.0 | available, not exercised by this PR | `~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean --version` → 4.35.0; `atlas/ANA-004-SYMBOLGAME/lean` holds 11 tracked `.lean` files. No Lean file is touched by this PR. |
| Live / provider | unavailable by design | finite-only slices; no spend authorized. |
| Atlas symbol-game Rust (`atlas/ANA-004-SYMBOLGAME/code`) | pins rust toolchain `1.100.1` in its `rust-toolchain.toml` | not installed here; that project's lane is out of scope for this PR. |

## What this PR does not do

No deletions anywhere (archive copies of theory/canon stay in place);
nothing under `dag/`, `fm/lean` or `atlas/`; no behaviour changes — the
restored crates are byte-identical to the archive except the path repairs
enumerated in the PR body.

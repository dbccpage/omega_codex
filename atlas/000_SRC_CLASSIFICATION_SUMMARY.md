# `src/` classification audit: summary

Source commit `ce25cb7930a28ee860edae25bc2bc8c91d549684`. Full records: [000_SRC_CLASSIFICATION_AUDIT.json](000_SRC_CLASSIFICATION_AUDIT.json). Check: `python3 atlas/000_validate_src_classification_audit.py` (add `--self-test` for the negative controls).

AuthorityEffect: None. Every disposition is a recommendation. Nothing was moved, deleted or edited.

## What "content reviewed" means here

A script parsed the full text of all 9,115 files (no binaries, LFS pointers or submodules). Ownership rules were written from the module documentation read directory by directory, then refined with per-file signals. **Files were not individually read for meaning.** Treat MEDIUM records as a first pass, and check a file before acting on it, including a HIGH one.

| Coverage | Count |
|---|---|
| Tracked entries / records / unique paths | 9,115 / 9,115 / 9,115 |
| Content reviewed (scripted) | 9,115 |
| Metadata only | 0 |
| Unresolved ownership | 25 |
| Missing / duplicate paths | 0 / 0 |

## Files and bytes by programme

| Programme | Files | Live (not archived) | Bytes |
|---|---|---|---|
| MATH | 2137 | 648 | 28,798,374 |
| OEOS | 1464 | 3 | 18,020,859 |
| WDP | 1012 | 1 | 12,298,165 |
| PAPER | 913 | 362 | 11,237,048 |
| PHYSICS | 592 | 411 | 9,903,117 |
| OPERADS | 516 | 38 | 7,674,814 |
| WOLAND | 458 | 115 | 33,679,339 |
| CODA | 358 | 0 | 6,842,726 |
| SYMBOL_GAME | 280 | 3 | 2,973,500 |
| DDC | 277 | 0 | 4,705,600 |
| OTHER/SHARED_INFRASTRUCTURE | 217 | 2 | 7,873,983 |
| OTHER/NORMAL_FORMS | 168 | 55 | 4,315,120 |
| EIS | 116 | 2 | 2,494,959 |
| PCIV | 96 | 0 | 1,783,889 |
| LGGR | 78 | 1 | 1,022,121 |
| OTHER/ALEPHIR | 77 | 77 | 1,580,578 |
| OTHER/ECONOMICS | 66 | 65 | 349,934 |
| OTHER/ALEPH | 63 | 53 | 711,690 |
| OTHER/CHEMISTRY | 55 | 55 | 451,548 |
| OTHER/BIOLOGY | 49 | 49 | 271,049 |
| OTHER/MACHINE_LEARNING | 42 | 42 | 216,781 |
| COGOPS | 29 | 0 | 234,606 |
| PRIME_ALGOS | 26 | 0 | 619,414 |
| OTHER/UNRESOLVED | 25 | 0 | 145,422 |
| OTHER/ANOMALON | 1 | 0 | 17,398 |

## Disposition and confidence

| Disposition | Files |
|---|---|
| ARCHIVE_ONLY | 3357 |
| MERGE_CANDIDATE | 2319 |
| RETIRE_CANDIDATE | 913 |
| RETAIN_SHARED | 750 |
| MOVE_TO_PROGRAMME | 605 |
| MOVE_TO_PAPER | 588 |
| RETAIN_PROGRAMME | 557 |
| REVIEW_REQUIRED | 25 |
| EXTRACT_AND_SPLIT | 1 |

| Confidence | Files |
|---|---|
| HIGH | 5084 |
| MEDIUM | 4006 |
| LOW | 25 |

## Duplicates

- **Exact:** 395 same-content groups inside `src/` covering 833 files (393 groups above 40 bytes). 275 of those groups pair `_archive_omega_engine` with `_archive_rust_files`; 94 are within `_archive_rust_files`.
- **Semantic candidates:** 1,466 file pairs whose public declaration names overlap by 70% or more. 592 pair the two large archives, 582 pair `_archive_rust_files` with `src/math`, 186 are within `src/physics` (for example `quantum_physics/mub` and `quantum_physics/representations/mub`), 48 pair `_archive_solver` with `solvers`. These are candidates, not proven duplicates.
- Copies that also exist under `atlas/` are listed per record in `external_exact_duplicates`.

## WDP to Aleph

Files with WDP as primary or secondary programme:

| WDP-to-Aleph category | Files |
|---|---|
| HISTORICAL_DEMONSTRATION | 590 |
| CORRESPONDENCE_NOT_ESTABLISHED | 439 |
| PARTIAL_IN_ALEPH_CANDIDATE | 339 |
| INDEPENDENT_ALGORITHM_CANDIDATE | 65 |

"Partial" means two or more distinctive declaration names also occur in `src/aleph` or `fm/lean/Aleph`. It is a name overlap only and **does not show that any WDP capability has been absorbed**. 296 of those files match Lean names only, with no Rust counterpart in `src/aleph`. Each record lists its names and counterpart files under `wdp_aleph`. Examples worth checking first:

- `wdp/genesis_questions.rs` with `0.1.3.1.1.ContextEvaluation.lean` and `0.2.2.0.0.ObserverResolution.lean`.
- `wdp/ddc/mod.rs` with `0.4.1.0.0.IntegerCochains.lean`.
- `math/information_theory/succession/primitive_passage.rs` (archive) with `0.3.3.0.0.Passage.lean`.

## Paper relocation candidates

| Paper | Move to paper | Already copied (retire candidate) | Merge candidate | Total |
|---|---|---|---|---|
| ANA-021-PROJ-OBS | 24 | 1 | 0 | 25 |
| ANA-200-SR-GR | 42 | 51 | 0 | 93 |
| ANA-300-TFQM | 148 | 0 | 12 | 160 |
| ANA-301-QM-FROM-CLASSICAL-ACTION | 6 | 8 | 0 | 14 |
| ANA-310-MUB6 | 330 | 176 | 68 | 574 |
| ANA-311-MAJORANA | 22 | 9 | 0 | 31 |
| ANA-320-FSP | 16 | 0 | 0 | 16 |

"Already copied" files are byte-identical to a file under that paper. Which copy is canonical still needs deciding. `physics/quantum_physics` is one crate: moving single paper modules out of it needs a package boundary first, so read its `MOVE_TO_PAPER` entries as logical ownership.

## Cross-programme dependency concerns

- **Shared physics depends on paper code.** `physics/quantum_physics` includes verification modules and path crates (Majorana, fermion sign, general relativity) that belong to papers. Moving those papers out would break the library unless the dependency is inverted.
- **OEOS and WDP depend on each other** (file references in both directions), so neither archive slice can be lifted out alone.
- **LGGR, PRIME_ALGOS and the shared substrate lean on MATH and DDC**, which should stay shared.
- **The Symbol Game source is not in `src/`.** Its tests are archived here, while a `symbol_game` crate sits in `atlas/ANA-004-SYMBOLGAME/code/`.
- Dependencies come from `mod`, `include!`, `crate::` paths and Cargo path entries. Cross-crate `use` statements are not resolved per file, and no build was run.

## Unresolved ownership (25 files)

- `_archive_omega_engine/alpha_engine` and its tests: a "Paper 6 harness" with no identified Atlas paper.
- Six loose files at the root of `_archive_rust_files` (`comparison_propagation.rs`, `iterative_drop.rs`, `reconstruction_certificate.rs`, `signed_tensor_crossing.rs`, `lib.rs`, `build.rs`).
- Two empty placeholder directories (`authorization`, `evaluation`).

## Historical implementations worth recovering

Picked from archived implementations with no detected duplicate, by size and module documentation. This is a shortlist to inspect, not a quality judgement.

| Path under `src/` | What it is | Programme |
|---|---|---|
| `_archive_omega_engine/woland/descent_gate.rs` | Report-descent and F2 parity obstruction gate | WOLAND |
| `_archive_omega_engine/woland/complete_bout.rs` | Seven-act application controller with injected IO and checks | WOLAND |
| `_archive_omega_engine/woland/providers/` | Model provider transport with pricing and limits | WOLAND |
| `_archive_omega_engine/prompt_workbench/` | Witnessed-slot prompt workbench core | SYMBOL_GAME |
| `_archive_rust_files/protocol/obstruction_transfer/` | Test of whether recorded repair steps transfer between cases | DDC |
| `_archive_useful_oe_files/expressibility.rs`, `fitness.rs`, `habit_crystallizer.rs` | Substrate-extension, prompt fitness and habit modules | PCIV |
| `_archive_omega_engine/wdp/prime_algos/` | Prime triad candidate intake and descent engine | PRIME_ALGOS |
| `_archive_omega_engine/epistemic_immune_system/` | Four-gate immune engine (also copied under `_archive_rust_files/protocol`) | EIS |

## Readiness for consolidation

- **Closest to ready:** AlephIR, Aleph and Normal Forms (self-contained crates); Majorana, classical-action wave and SR-GR (byte-identical copies already in the paper).
- **Needs one decision first:** EIS, PCIV, Operads and Woland, because nearly all their code is in two parallel archives. Pick which archive is the source.
- **Not ready:** WDP (correspondence unproven), the MUB and finite quantum mechanics code (package boundaries), and anything marked LOW.

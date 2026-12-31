# `src/` classification audit: summary

Source snapshot: branch `added-oe-v0.2-files-to-src` at `1f6078e4b9` merged with `main` at `a98186ae39` (tree `e5b6b30316`). That branch is not merged yet, so paths it adds are not on `main`. Full records: [000_SRC_CLASSIFICATION_AUDIT.json](000_SRC_CLASSIFICATION_AUDIT.json). Check: `python3 atlas/000_validate_src_classification_audit.py` (add `--self-test` for the negative controls).

AuthorityEffect: None. Every disposition is a recommendation. Nothing was moved, deleted or edited.

## What "content reviewed" means here

A script parsed the full text of 12,214 files. Six binary files (four `.rlib` build outputs, one `.npz`, one `corpus.txt`) are metadata only. Ownership rules were written from the module documentation read directory by directory, then refined with per-file signals. **Files were not individually read for meaning.** Treat MEDIUM records as a first pass, and check a file before acting on it, including a HIGH one.

| Coverage | Count |
|---|---|
| Tracked entries / records / unique paths | 12,220 / 12,220 / 12,220 |
| Content reviewed (scripted) | 12,214 |
| Metadata only | 6 |
| Unresolved ownership | 61 |
| Missing / duplicate paths | 0 / 0 |

## What changed since the first audit

The first audit covered 9,115 files at `ce25cb7930`. This one adds 3,107 and drops 2 (`_archive_omega_engine/authorization/.gitkeep`, `_archive_useful_oe_files/autopdb.rs`); 42 existing files changed content. 3,086 of the additions are under `_archive_useful_oe_files`; the other 21 came from `main`.

| Added under `_archive_useful_oe_files` | Files | Mostly |
|---|---|---|
| `omega_core/src` | 1,699 | MATH 1,196, PHYSICS 236, OEOS 151 |
| `courage/.intelligence` | 678 | COGOPS 385, OEOS 210, PCIV 42, EIS 41 |
| `courage/.cognition` | 398 | PCIV |
| `courage/.compost` | 207 | PCIV |
| `courage` code and tests, `omega_core` root and tests | 104 | OEOS, MACHINE_LEARNING |

780 of the new files are byte-identical to a file outside `src/`, mostly in `experiments/omega_engine/` and `omega_engine/moscow/`. Which copy to keep is open. The lambda modules under `omega_core/src/ascent` were assigned by keywords in their names and headers, the weakest assignment in this audit.

## Files and bytes by programme

| Programme | Files | Live (not archived) | Bytes |
|---|---|---|---|
| MATH | 3333 | 648 | 46,991,485 |
| OEOS | 1895 | 3 | 26,738,385 |
| WDP | 1012 | 1 | 12,298,165 |
| PAPER | 913 | 362 | 11,237,048 |
| PHYSICS | 828 | 411 | 13,362,839 |
| PCIV | 751 | 0 | 12,865,749 |
| OPERADS | 516 | 38 | 7,674,814 |
| WOLAND | 468 | 124 | 33,754,442 |
| COGOPS | 414 | 0 | 94,608,097 |
| CODA | 358 | 0 | 6,842,726 |
| SYMBOL_GAME | 280 | 3 | 2,973,500 |
| DDC | 277 | 0 | 4,705,600 |
| OTHER/SHARED_INFRASTRUCTURE | 225 | 2 | 8,058,235 |
| OTHER/NORMAL_FORMS | 178 | 65 | 4,482,016 |
| EIS | 160 | 2 | 2,573,565 |
| OTHER/BIOLOGY | 87 | 49 | 874,595 |
| OTHER/ALEPHIR | 79 | 79 | 1,696,509 |
| LGGR | 78 | 1 | 1,022,121 |
| OTHER/ECONOMICS | 67 | 65 | 353,902 |
| OTHER/MACHINE_LEARNING | 64 | 42 | 511,931 |
| OTHER/ALEPH | 63 | 53 | 711,690 |
| OTHER/UNRESOLVED | 61 | 0 | 147,117 |
| OTHER/CHEMISTRY | 61 | 55 | 516,942 |
| PRIME_ALGOS | 51 | 0 | 1,042,182 |
| OTHER/ANOMALON | 1 | 0 | 17,398 |

## Disposition and confidence

| Disposition | Files |
|---|---|
| ARCHIVE_ONLY | 5764 |
| MERGE_CANDIDATE | 2781 |
| RETIRE_CANDIDATE | 925 |
| MOVE_TO_PROGRAMME | 766 |
| RETAIN_SHARED | 750 |
| MOVE_TO_PAPER | 588 |
| RETAIN_PROGRAMME | 578 |
| REVIEW_REQUIRED | 67 |
| EXTRACT_AND_SPLIT | 1 |

| Confidence | Files |
|---|---|
| MEDIUM | 7016 |
| HIGH | 5137 |
| LOW | 67 |

## Duplicates

- **Exact:** 608 same-content groups inside `src/` covering 1,357 files (601 groups above 40 bytes). 275 of those pair `_archive_omega_engine` with `_archive_rust_files`; 208 are within `_archive_useful_oe_files`; 94 within `_archive_rust_files`.
- **Semantic candidates:** 1,511 file pairs whose public declaration names overlap by 70% or more. 592 pair the two large archives, 582 pair `_archive_rust_files` with `src/math`, 186 are within `src/physics` (for example `quantum_physics/mub` and `quantum_physics/representations/mub`), 48 pair `_archive_solver` with `solvers`. These are candidates, not proven duplicates.
- Copies that also exist under `atlas/` are listed per record in `external_exact_duplicates`.

## WDP to Aleph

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

## Unresolved ownership (61 files)

- 37 lambda tower modules under `_archive_useful_oe_files/omega_core/src` whose headers identify no subject.
- `_archive_omega_engine/alpha_engine` and its tests: a "Paper 6 harness" with no identified Atlas paper.
- Six loose files at the root of `_archive_rust_files` (`comparison_propagation.rs`, `iterative_drop.rs`, `reconstruction_certificate.rs`, `signed_tensor_crossing.rs`, `lib.rs`, `build.rs`).
- One empty placeholder directory (`evaluation`).
- The six binary files are also marked for review.

## Historical implementations worth recovering

Picked from archived implementations with no detected duplicate, by size and module documentation. This is a shortlist to inspect, not a quality judgement.

| Path under `src/` | What it is | Programme |
|---|---|---|
| `_archive_omega_engine/woland/descent_gate.rs` | Report-descent and F2 parity obstruction gate | WOLAND |
| `_archive_omega_engine/woland/complete_bout.rs` | Seven-act application controller with injected IO and checks | WOLAND |
| `_archive_omega_engine/woland/providers/` | Model provider transport with pricing and limits | WOLAND |
| `_archive_omega_engine/prompt_workbench/` | Witnessed-slot prompt workbench core | SYMBOL_GAME |
| `_archive_rust_files/protocol/obstruction_transfer/` | Test of whether recorded repair steps transfer between cases | DDC |
| `_archive_useful_oe_files/omega_core/src/compiler/` | AutoP `.atp` compiler frontend and code generation (copies may exist under `atlas/ANA-030-SMPLX`) | OEOS |
| `_archive_useful_oe_files/omega_core/src/omega_engine/oe_infrastructure/motif_mining.rs` | Motif mining from earlier runs | EIS |
| `_archive_useful_oe_files/expressibility.rs`, `fitness.rs`, `habit_crystallizer.rs` | Substrate-extension, prompt fitness and habit modules | PCIV |
| `_archive_omega_engine/wdp/prime_algos/` | Prime triad candidate intake and descent engine | PRIME_ALGOS |
| `_archive_omega_engine/epistemic_immune_system/` | Four-gate immune engine (also copied under `_archive_rust_files/protocol`) | EIS |

## Readiness for consolidation

- **Closest to ready:** AlephIR, Aleph and Normal Forms (self-contained crates); Majorana, classical-action wave and SR-GR (byte-identical copies already in the paper).
- **Needs one decision first:** EIS, PCIV, Operads and Woland, because nearly all their code is in two parallel archives. Pick which archive is the source.
- **Not ready:** WDP (correspondence unproven), the MUB and finite quantum mechanics code (package boundaries), and anything marked LOW.

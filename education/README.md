# Education reference import

AuthorityEffect: None.

This directory is a **reference import**, not a standalone
education application, a newly verified implementation, or an active QM build
target. The maintainer approved this reference-only disposition on 2026-10-26.
The source material's historical status labels and commands are retained as
source text, not adopted as claims about this checkout.

## Provenance and inventory

The six imported folders were copied from
a private upstream repository at commit 2ce57b4f06ff670e4b2bf673b6790effbd9575c8.
At import (commit `92a639ddc`) all 1,033 file paths, Git blob identities and modes matched
that source. On 2026-10-26 the folders were renamed to descriptive names, links into the
private upstream were removed, and references were updated to the renamed folders and to the
in-repo copies under `atlas/`. That edit changed 379 files.
[IMPORT_PROVENANCE.json](IMPORT_PROVENANCE.json) records the exact source, the directory tree
identities, counts and inventory digest at import, and under `post_import_edits` the folder
renames and each edited file with its original and current sha256.

[U1 Genesis](004_u1_genesis/README.md) brings the introductory toys, primitives, ongoing readings, foundations and language into a single course. Its [source guide](004_u1_genesis/history_and_reconstruction.md) compares the historical editions with the reconstruction at the two grips. For the earlier sequence, read [Pre-Genesis](../atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/education/README.md), [S(n)](../atlas/papers/000_anomalon_cosmos/ANA-001-SN/education/README.md) and [MSS-N](../atlas/papers/000_anomalon_cosmos/ANA-002-MSSN/education/README.md). The import counts below refer to the recorded editions.

| Folder | Stage | Files |
| --- | --- | ---: |
| [000_u0_eschaton](000_u0_eschaton/README.md) | U0 first-person experience | 1 guide and 6 lessons, written here |
| [001_pregenesis (moved to ANA-000-PREGEN/education)](../atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/education/README.md) | Pre-Genesis | 22 imported |
| [002_sn (moved to ANA-001-SN/education)](../atlas/papers/000_anomalon_cosmos/ANA-001-SN/education/README.md) | S(n) | 97 imported |
| [003_mssn (moved to ANA-002-MSSN/education)](../atlas/papers/000_anomalon_cosmos/ANA-002-MSSN/education/README.md) | MSS-N | 346 imported |
| [004_u1_genesis](004_u1_genesis/README.md) | U1 Genesis | 346 teaching files brought together here, plus the entrance and source guide |
| ↳ [Start here](004_u1_genesis/start_here/README.md) | Toys and reading aids | 24 at consolidation |
| ↳ [Primitives](004_u1_genesis/primitives/README.md) | Frozen derivation and Eschaton lessons | 158 at import, 241 at consolidation |
| ↳ [Reading notes](004_u1_genesis/reading_notes/README.md) | Genesis Ongoing | 77 at consolidation |
| ↳ [Foundations](004_u1_genesis/foundations/this_repo.md) | Research reviews | 3 at consolidation |
| ↳ [Language](004_u1_genesis/language/SPEC.md) | Admit | 1 at consolidation |
| [8_witnessed_difference_programme](8_witnessed_difference_programme/README.md) | WDP | 329 imported |
| [9_omega_engine_documentation](9_omega_engine_documentation/) | Omega Engine curriculum | 1,540 moved from anomalon |

This destination import does not establish that the upstream files were deleted,
that ownership transferred, or that all included mathematics or code is correct.
The three strands came from the numbered folders in the
[pre-move education tree](https://github.com/dbccpage/omega_codex/tree/8fde2d2793a6e77f1d27480f93fa16d904efc966/education).
The import manifest preserves their earlier locations and digests.

For current links from the teaching strands to the DAG, the Atlas and the archived reviews, see the [Genesis evidence crosswalk](../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/docs/provenance_crosswalk.md).

## Dependencies and replay limits

The folders retain executable source as well as prose: Python, Lean, Rust, SQL
and notebooks. The three strand checkers are:

```sh
python atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/education/code/check_pre_genesis.py
python atlas/papers/000_anomalon_cosmos/ANA-001-SN/education/code/check_sn.py
python atlas/papers/000_anomalon_cosmos/ANA-002-MSSN/education/code/check_mssn.py
```

They use the retained in-repo recognizer. Old test
receipts remain historical evidence at their recorded source and environment;
they are not fresh QM test results. The five included Lean toolchain files all
declare Lean 4.35.0, which is not a claim that those packages were rebuilt here.

Upstream reproduction commands still use the upstream folder layout.
The [Genesis grammar checker](004_u1_genesis/primitives/code/check_genesis.py) uses the same in-repository recognizer as the Pre-Genesis strand. The [three Genesis Ongoing notebooks](004_u1_genesis/reading_notes/curriculum/README.md) read the selected XRY examples from the numbered archive. The [whole-edition checker](004_u1_genesis/reading_notes/code/check_h3_pin.py) compares the teaching mirror with the frozen H3 edition. For an exact match, point it at a clean checkout of the recorded H3 commit with `--root`.

For historical replay, use a separate, complete upstream checkout at the exact
source commit above, follow its
upstream documentation,
and supply each documented external source/environment dependency there.
Changing only the working directory in QM does not restore the old context.
No dependency installation, successful replay or upstream deletion is asserted.

Relative links inside the folders were preserved, apart from the renames above. A simple inline-link existence scan found
235 source-resolvable relative-link occurrences that no longer resolve here;
722 other misses were already unresolved at the source pin. These are a
heuristic migration census, not a complete Markdown or semantic-link audit.
Use the pinned upstream context when a retained link leaves these six folders.

## Authority and integration boundary

The existing QM source populations, tests and CI configuration were not changed
to register this reference corpus. A passing QM check does not imply these
educational examples were checked. No new gate or global axiom restriction is
introduced: any Genesis-local `Classical.choice` restriction remains local to
its original audit and does not become QM policy.

Making this corpus standalone would be a separate, explicitly scoped migration:
resolve dependency ownership and paths, update live instructions, and obtain
source-bound replay evidence without rewriting historical receipts. This import
does not claim that work is complete.
